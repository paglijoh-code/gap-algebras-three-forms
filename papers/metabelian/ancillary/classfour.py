"""Class four with two-dimensional center: every pencil type of every row, and the seven explicit counts.

A row is (r, u, v, i, q, e): r letters, i of them inactive, w = r-i, u = dim Y, v = dim J^2 N, general rank q,
and dim Der g - n >= e.  A pencil type is (right indices, left indices, regular part), the regular part being a
list of partitions, one for each eigenvalue.  All ranks are ranks of integer matrices over Q."""
from itertools import combinations
from math import comb
from multiprocessing import Pool
from flint import fmpz_mat
import minimal
import redundant


def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def rank(M):
    return fmpz_mat(M).rank() if M and M[0] else 0


def parts(n, k=None, mx=None):
    """partitions of n (into k positive parts)"""
    mx = n if mx is None else mx
    if n == 0:
        if k in (None, 0):
            yield ()
        return
    if k == 0:
        return
    for a in range(min(n, mx), 0, -1):
        for t in parts(n-a, None if k is None else k-1, a):
            yield (a,)+t


def spectra(d):
    """multisets of nonempty partitions of total size d"""
    allp = [p for s in range(1, d+1) for p in parts(s)]

    def go(rem, start):
        if rem == 0:
            yield ()
            return
        for a in range(start, len(allp)):
            if sum(allp[a]) <= rem:
                for t in go(rem-sum(allp[a]), a):
                    yield (allp[a],)+t
    return list(go(d, 0))


def types(w, u, q):
    for a in range(q+1):
        for Rs in parts(a, w-q):
            for b in range(q-a+1):
                for Ls in parts(b, u-q):
                    for reg in spectra(q-a-b):
                        yield Rs, Ls, reg


def build(Rs, Ls, reg):
    """the two u x w matrices of a pencil; the eigenvalues are 1, 3, 7, 13, ..."""
    w = sum(a+1 for a in Rs)+sum(Ls)+sum(map(sum, reg))
    u = sum(Rs)+sum(a+1 for a in Ls)+sum(map(sum, reg))
    A = [[[0]*w for _ in range(u)] for _ in range(2)]
    x = y = 0
    for a in Rs:
        for k in range(a):
            A[0][y+k][x+k] = A[1][y+k][x+k+1] = 1
        x += a+1
        y += a
    for a in Ls:
        for k in range(a):
            A[0][y+k][x+k] = A[1][y+k+1][x+k] = 1
        x += a
        y += a+1
    for e, p in enumerate(reg):
        for s in p:
            for k in range(s):
                A[0][y+k][x+k] = 1
                A[1][y+k][x+k] = e*e+e+1
                if k:
                    A[1][y+k-1][x+k] = 1
            x += s
            y += s
    return A, w, u


def stabilizer(A, w, u):
    """dimension of the pairs in gl(W)+gl(Y)+gl(X) annihilating the pencil"""
    M = []
    for t in range(2):
        for p in range(w):
            for a in range(u):
                row = [0]*(w*w+u*u+4)
                for c in range(u):
                    row[w*w+a*u+c] += A[t][c][p]
                for c in range(w):
                    row[c*w+p] -= A[t][a][c]
                for c in range(2):
                    row[w*w+u*u+2*c+t] -= A[c][a][p]
                M.append(row)
    return w*w+u*u+4-rank(M)


def koszul(A, w, u, b):
    """rank of Lambda^b W x X -> Lambda^(b-1) W x Y"""
    if b > w or b < 1:
        return 0
    I = {s: n for n, s in enumerate(combinations(range(w), b-1))}
    M = []
    for s in combinations(range(w), b):
        for t in range(2):
            row = [0]*(u*len(I))
            for pos, p in enumerate(s):
                o = u*I[s[:pos]+s[pos+1:]]
                for a in range(u):
                    row[o+a] += (-1)**pos*A[t][a][p]
            M.append(row)
    return rank(M)


def test(job):
    typ, rows = job
    A, w, u = build(*typ)
    sW = stabilizer(A, w, u)
    d = [koszul(A, w, u, b) for b in range(5)]
    L2 = w*u-d[2]
    few = len(typ[2]) < 4
    out = []
    for r, v, e in rows:
        i = r-w
        K = 2+u+v
        need = r+K+e
        p2, p3 = C(r, 2), C(r, 3)
        if few and L2 < v:
            continue
        rad = 2*u+2*v+u*v+r*K
        sA = sW+i*r
        free = 2*r*v+p2*K
        if r*r+4+u*u+v*v+rad-(2*r*u+r*u*v+free-2*p2*v-p3*(u+2)) < need:                  # (i)
            continue
        if v == 1:                                                                     # (ii)
            f1 = 2*(r-1)+u-2*(r-1)
            f2 = 2*(r-2)+2*u+1-2*(2*r-3)
            if r*r+4+u*u+1+rad-(2*r*u+2*r+(u+2)*p2-2*p3+min(f1, f2)) < need:
                continue
        if few:                                                                        # (iii)
            d4 = sum(C(i, a)*d[4-a] for a in range(4))
            if sA+v*v+rad-(v*L2+free-p3*(u+2)+d4) < need:
                continue
        zero = (1, u*C(i, 2))
        more = (max(i, 1), min(2*w, u+v if v <= 2 else 2*w)*C(i, 2))
        up = max(sA+rad-g-(u+2)*p2-2*r*v+2*C(w, 3)+2*i*C(w, 2)+last for g, last in (zero, more))   # (iv)
        if up >= need:
            out.append((r, v, i, typ, up-need))
    return out


def unit(i, r):
    return [int(j == i) for j in range(r)]


def explicit(r, v, M, D):
    """stabilizer of (M, D), dim Gamma, dim E and the bound (iv) for M[j][t], D[j][s] in P^* (u = 2)"""
    u = 2
    tr = {t: k for k, t in enumerate(combinations(range(r), 3))}
    pr = list(combinations(range(r), 2))

    def wedge(a, pq):
        out = {}
        for p in range(r):
            if a[p] and p not in pq:
                s = tuple(sorted((p,)+pq))
                out[tr[s]] = (-1)**s.index(p)*a[p]
        return out
    eq = [[0]*(v*len(pr)) for _ in range(u*len(tr))]
    for j in range(u):
        for s in range(v):
            for c, pq in enumerate(pr):
                for k, x in wedge(D[j][s], pq).items():
                    eq[j*len(tr)+k][s*len(pr)+c] = x
    X, n = fmpz_mat(eq).nullspace()
    Gam = [[int(X[a, b]) for a in range(v*len(pr))] for b in range(n)]
    img = []
    for j in range(u):
        for pq in pr:
            row = [0]*(2*len(tr))
            for t in range(2):
                for k, x in wedge(M[j][t], pq).items():
                    row[t*len(tr)+k] += x
            img.append(row)
    for g in Gam:
        for s in range(v):
            for p in range(r):
                for t in range(2):
                    row = [0]*(2*len(tr))
                    for c, pq in enumerate(pr):
                        if g[s*len(pr)+c]:
                            for k, x in wedge(unit(p, r), pq).items():
                                row[t*len(tr)+k] += x*g[s*len(pr)+c]
                    img.append(row)
    E = rank(img)
    size = r*r+4+u*u+v*v
    eqs = []
    for j in range(u):
        for t in range(2):
            for p in range(r):
                q = [0]*size
                for c in range(r):
                    q[c*r+p] += M[j][t][c]
                for c in range(2):
                    q[r*r+2*t+c] += M[j][c][p]
                for c in range(u):
                    q[r*r+4+u*c+j] -= M[c][t][p]
                eqs.append(q)
        for s in range(v):
            for p in range(r):
                q = [0]*size
                for c in range(r):
                    q[c*r+p] += D[j][s][c]
                for c in range(u):
                    q[r*r+4+u*j+c] += D[c][s][p]
                for c in range(v):
                    q[r*r+4+u*u+v*c+s] -= D[j][c][p]
                eqs.append(q)
    st = size-rank(eqs)
    K = 2+u+v
    return st, len(Gam), E, st+2*u+2*v+u*v+r*K-len(Gam)-(u+2)*C(r, 2)-2*r*v+E


def seven():
    for r, v, name, need, want in (
            (4, 1, "one", 13, (10, 3, 8, 11)), (4, 2, "left", 15, (17, 6, 6, 13)), (5, 2, "left", 17, (25, 8, 12, 11)),
            (5, 1, "xy", 16, (20, 1, 12, 14)), (5, 1, "x^2", 16, (21, 4, 15, 15)),
            (5, 2, "x^2,y^2", 17, (20, 8, 18, 12)), (5, 2, "x^2,xy", 17, (21, 8, 18, 13))):
        x, y, p, o = unit(0, r), unit(1, r), unit(2, r), [0]*r
        M, D = {"one": ([(x, y), (p, o)], [[o], [p]]), "left": ([(x, o), (o, x)], [[x, o], [o, x]]),
                "xy": ([(x, o), (y, o)], [[y], [x]]), "x^2": ([(x, o), (y, o)], [[x], [o]]),
                "x^2,y^2": ([(x, o), (y, o)], [[x, o], [o, y]]), "x^2,xy": ([(x, o), (y, o)], [[x, y], [o, x]])}[name]
        got = explicit(r, v, M, D)
        print("   (r,v) =", (r, v), name, "stabilizer, Gamma, E, upper bound:", got, "needed:", need)
        assert got == want and got[3] < need


if __name__ == "__main__":
    rows = set()
    for h, i, l, R, d, v, u, q, mu, *_ in redundant.rows(8):
        rows.add((h+R, u, v, i+R, q, mu-2+R+l))
    a = len(rows)
    for r, i, l, s, u, v, q, b, k, nu in minimal.run(2, 0, 15):
        rows.add((r, u, v, i, q, r-1+s+l))
    print("rows:", a, "with R > 0,", len(rows), "in all")
    assert (a, len(rows)) == (115, 166)
    jobs = {}
    for r, u, v, i, q, e in rows:
        jobs.setdefault((r-i, u, q), set()).add((r, v, e))
    jobs = [(t, sorted(J)) for key, J in sorted(jobs.items()) for t in types(*key)]
    with Pool() as P:
        left = [x for o in P.imap(test, jobs, 8) for x in o]
    print("pencil types:", len(jobs), " tests:", sum(len(J) for _, J in jobs), " left:", len(left))
    assert (len(jobs), sum(len(J) for _, J in jobs), len(left)) == (172, 1262, 30)
    big = {x for x in left if sum(map(sum, x[3][2])) > 2}
    print("   u > 2:", sorted({(x[0], x[1], x[2], x[3][2], x[4]) for x in big}))
    assert all(x[1] == 2 and x[3] in (((), (), ((1,)*3,)), ((), (), ((1,)*4,))) and x[4] < 2*sum(x[3][2][0])-3 for x in big)
    small = {}
    need = {}
    for x in set(left)-big:
        small.setdefault((x[3], x[1]), set()).add(x[0])
        r, v, e = x[0], x[1], min(e for t, J in jobs if t == x[3] for r, v, e in J if (r, v) == x[:2])
        need[x[3], x[1], x[0]] = r+4+v+e
    one, lft, sc, two, jor = ((1,), (), ((1,),)), ((), (1,), ()), ((), (), ((1, 1),)), ((), (), ((1,), (1,))), ((), (), ((2,),))
    print("   u = 2: (type, v): r", *small.items(), sep="\n      ")
    assert small == {(one, 1): {3, 4}, (lft, 1): {3, 4, 5}, (sc, 1): {3, 4, 5}, (two, 1): {3, 4}, (jor, 1): {3, 4},
                     (lft, 2): {3, 4, 5}, (sc, 2): {5}}
    for key, n in (((one, 1, 4), 13), ((lft, 2, 4), 15), ((lft, 2, 5), 17), ((sc, 1, 5), 16), ((sc, 2, 5), 17)):
        assert need[key] == n
    seven()
