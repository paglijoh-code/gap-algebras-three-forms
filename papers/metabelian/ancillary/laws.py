"""The small laws of class four: all laws with given leading data (M, D, gamma), u = z = 2.

For each normal form F is the linear space of the free coefficients, Z = a+F the affine space of the laws with these data
and Q the group of flag-preserving maps that fix the data.  Either Q has no open orbit on Z: then the rank of
Lie Q -> F is smaller than dim F on a full grid of a slice; or a point with an open orbit is found, and a deformation of it
with a smaller center or a smaller derivation algebra.  All ranks are ranks of integer matrices over Q."""
import random
from itertools import combinations, product
from math import gcd, prod
from multiprocessing import Pool
import numpy as np
from flint import fmpz_mat


def rank(A):
    A = [[int(x) for x in row] for row in A]
    return fmpz_mat(A).rank() if A and A[0] else 0


def null(A, n):
    """primitive integral basis of the rational kernel of the rows of A"""
    A = [[int(x) for x in row] for row in A]
    A = [row for row in A if any(row)] or [[0]*n]
    X, k = fmpz_mat(A).nullspace()
    out = []
    for j in range(k):
        v = [int(X[i, j]) for i in range(n)]
        g = gcd(*v)
        out.append([x//g for x in v])
    assert all(abs(x) < 10**6 for v in out for x in v)
    return out


def evaluation(a):
    """rows: the elementary maps e_i -> e_k applied to the law a; columns: coefficients (x < y; z)"""
    n = len(a)
    E = np.zeros((n, n, n, n, n), dtype=np.int64)
    for k in range(n):
        for i in range(n):
            E[k, i, :, :, k] += a[:, :, i]
            E[k, i, i, :, :] -= a[k]
            E[k, i, :, i, :] -= a[:, k]
    x, y = np.triu_indices(n, 1)
    return E[:, :, x, y].reshape(n*n, -1)


def der(a):
    return len(a)**2-rank(evaluation(a))


def center(a):
    n = len(a)
    return n-rank(a.transpose(1, 2, 0).reshape(-1, n))


def jac(a, b):
    """cyclic sum of a(b(x,y),z) for all x, y, z"""
    c = np.einsum('xym,mzk->xyzk', b, a)
    return c+c.transpose(1, 2, 0, 3)+c.transpose(2, 0, 1, 3)


def put(a, i, j, k, c):
    a[i, j, k] += c
    a[j, i, k] -= c


def law(r, v, M, D, gamma):
    """letters 0..r-1, then X^* (2), Y^* (2), V^* (v)"""
    n = r+4+v
    a = np.zeros((n, n, n), dtype=np.int64)
    for p in range(r):
        for j in range(2):
            for t in range(2):
                put(a, p, r+2+j, r+t, M[j][t][p])
            for s in range(v):
                put(a, p, r+4+s, r+2+j, D[j][s][p])
    for s, (x, y) in enumerate(gamma):
        for p, q in combinations(range(r), 2):
            put(a, p, q, r+4+s, x[p]*y[q]-x[q]*y[p])
    return a


def family(a, r, v):
    n = len(a)
    free = [(i, j, k) for i, j in combinations(range(r), 2) for k in range(r, r+4)]
    free += [(p, r+4+s, r+t) for p in range(r) for s in range(v) for t in (0, 1)]
    cols = []
    for x in free:
        b = np.zeros_like(a)
        put(b, *x, 1)
        cols.append((jac(a, b)+jac(b, a)).reshape(-1))
        assert not jac(b, b).any()
    F = []
    for vec in null(np.array(cols).T, len(free)):
        b = np.zeros_like(a)
        for c, x in zip(vec, free):
            put(b, *x, c)
        F.append(b)
    return F, free


def group(a, r, v, free):
    """matrix of a basis of Lie Q in the elementary maps"""
    n = len(a)
    lev = [0]*r+[3]*2+[2]*2+[1]*v
    units = [(k, i) for k in range(n) for i in range(n) if lev[k] >= lev[i]]
    E = evaluation(a)[[k*n+i for k, i in units]]
    pos = [(x, y, z) for x, y in zip(*np.triu_indices(n, 1)) for z in range(n)]
    good = [pos.index(x) for x in free]
    bad = sorted(set(range(len(pos)))-set(good))
    G = np.zeros((0, n*n), dtype=np.int64)
    for g in null(E[:, bad].T, len(units)):
        row = np.zeros((1, n*n), dtype=np.int64)
        for c, (k, i) in zip(g, units):
            row[0, k*n+i] = c
        G = np.vstack([G, row])
    return G, good


def deform(b, r, v):
    """an ideal I and a two-cocycle phi on g/I with values in I such that b+phi has a smaller center or fewer derivations"""
    n = len(b)
    z0, d0 = center(b), der(b)
    X, Y = [r, r+1], [r+2, r+3]
    for shear in (0, 1):                             # shear: use the line of e_r + e_(r+1) in X^* instead of e_r
        if shear:
            B = np.eye(n, dtype=np.int64)
            B[r, r+1] = 1                            # new basis vector r is e_r+e_(r+1)
            Bi = np.eye(n, dtype=np.int64)
            Bi[r, r+1] = -1
            b = np.einsum('xi,yj,ijk,kz->xyz', B, B, b, Bi)
        for I in ([r+1], [r], X, X+Y, X+Y[:1], X+Y[1:], list(range(r, n))):
            rest = [x for x in range(n) if x not in I]
            if b[np.ix_(I, range(n), rest)].any():
                continue
            slots = [(x, y, k) for x, y in combinations(rest, 2) for k in I]
            cols = []
            for x in slots:
                f = np.zeros_like(b)
                put(f, *x, 1)
                cols.append((jac(b, f)+jac(f, b)).reshape(-1))
            Z = null(np.array(cols).T, len(slots))
            for _ in range(2):
                f = np.zeros_like(b)
                for vec in Z:
                    c0 = random.randrange(-3, 4)
                    for c, x in zip(vec, slots):
                        put(f, *x, c0*c)
                assert not jac(b+f, b+f).any() and not jac(f, f).any()
                z1, d1 = center(b+f), der(b+f)
                if z1 < z0 or d1 < d0:
                    return z0, z1, d0, d1, len(I)
    return None


def unit(i, r):
    return [int(j == i) for j in range(r)]


def forms():
    """the normal forms: name, r, v, M[j][t], D[j][s], gamma[s] as pairs of covectors"""
    for r in (3, 4, 5):
        x, y, o = unit(0, r), unit(1, r), [0]*r
        L = [("left", 1, [(x, o), (o, x)], [(x, o)])]
        if r < 5:
            s = [(x, o), (y, y)]
            L += [("two eigenvalues", 2, s, [(x, o), (x, y)]), ("scalar", 2, [(x, o), (y, o)], [(x, o), (x, y)]),
                  ("Jordan", 2, [(x, y), (y, o)], [(o, y), (y, x)])]
        if r == 3:
            L += [("right", 3, [(x, y), (unit(2, r), o)], [(o, unit(2, r))])]
        for name, m, M, Ds in L:
            for D in Ds:
                if D[0] != o and D[1] != o:
                    gs = [(D[0], D[1])]
                else:
                    a = D[0] if D[0] != o else D[1]
                    gs = [(a, unit(m, r))] if r > m else []
                    for co in product((0, 1, -1), repeat=m):
                        d = [*co]+[0]*(r-m)
                        if next((t for t in d if t), 0) == 1 and d != a:
                            gs.append((a, d))
                for g in gs:
                    yield name, r, 1, M, [[D[0]], [D[1]]], [g]
    x, y, p, o = unit(0, 3), unit(1, 3), unit(2, 3), [0]*3
    yield "left", 3, 2, [(x, o), (o, x)], [[x, o], [o, x]], [(x, y), (x, p)]


def one(job):
    num, (name, r, v, M, D, g) = job
    random.seed(num)
    a = law(r, v, M, D, g)
    assert not jac(a, a).any()
    F, free = family(a, r, v)
    G, good = group(a, r, v, free)
    d = len(F)
    ev = lambda b: G.dot(evaluation(b))[:, good]
    B = [ev(f) for f in F]
    rB = [rank(x) for x in B]
    vec = [[int(f[x]) for x in free] for f in F]
    best = None
    for _ in range(12):
        b = a+sum(random.randrange(-2, 3)*f for f in F)
        A = ev(b)
        q = rank(A)
        if q == d:
            res = deform(b, r, v)
            assert res, (name, r, g)
            return name, r, v, "open", d, res
        cur, k, chosen = [list(row) for row in A], q, []
        for i in sorted(range(d), key=lambda i: rB[i]):
            if k < d and rank(cur+[vec[i]]) > k:
                cur.append(vec[i])
                k += 1
                chosen.append(i)
        assert k == d
        size = prod(rB[i]+1 for i in chosen)
        if best is None or size < best[0]:
            best = size, A, chosen
    size, A, chosen = best
    for t in product(*[range(rB[i]+1) for i in chosen]):
        assert rank(A+sum(c*B[i] for c, i in zip(t, chosen))) < d
    return name, r, v, "no open orbit", d, size


if __name__ == "__main__":
    with Pool() as P:
        out = P.map(one, list(enumerate(forms())), 1)
    no = [x for x in out if x[3] != "open"]
    for x in out:
        if x[3] == "open":
            print("   open orbit:", *x[:3], "dim F", x[4], "center %d -> %d, derivations %d -> %d, dim I = %d" % x[5])
    print("normal forms:", len(out), " without open orbit:", len(no), "grid points:", sum(x[5] for x in no))
    assert (len(out), len(no)) == (46, 31) and sum(x[5] for x in no) == 2653
