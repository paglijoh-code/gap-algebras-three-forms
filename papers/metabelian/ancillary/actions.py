"""One-dimensional center: the list of numbers, the spaces of quadrics, and the fixed actions on H^2(P, K).

Also the one fixed action with z = 2 and a trivial summand.  All ranks are exact ranks over Q."""
import random
from itertools import combinations, combinations_with_replacement as multisets
from math import comb
from flint import fmpq, fmpq_mat, fmpz_mat


def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def rank(rows):
    return fmpq_mat(rows).rank() if rows and rows[0] else 0


def null(rows):
    """basis of the kernel of a matrix given by rows"""
    R, rk = fmpq_mat(rows).rref()
    n = R.ncols()
    piv = [next(j for j in range(n) if R[i, j] != 0) for i in range(rk)]
    out = []
    for f in sorted(set(range(n))-set(piv)):
        v = [fmpq(0)]*n
        v[f] = fmpq(1)
        for i, p in enumerate(piv):
            v[p] = -R[i, f]
        out.append(v)
    return out


def indep(vs):
    """indices of a greedy independent subset"""
    R, rk = fmpq_mat(vs).transpose().rref()
    return [next(j for j in range(R.ncols()) if R[i, j] != 0) for i in range(rk)]


# ---- the inequalities

def fits(h, l, mu, R, beta, c):
    return beta+c+R*(mu-h+l)-C(R+1, 2) <= h*h+1


def numbers():
    """(h, l, a, mu, d, R)"""
    out = set()
    for h in range(2, 8):
        for l in range(1, (h*h+3*h)//2+6):
            for a in range(1, min(l, C(h+1, 2))+1):
                q = C(h+1, 2)-a
                c = h-1 if q > 0 else 0
                for mu in range(max(h+1, q), h*h+3*h+40):
                    beta = max(mu-1+(2 if h == 3 else 0), (h**3-h)//3-h*l+l-a, 0)
                    for d in range(1, mu+1):
                        if 2*h+2*l+d+1 >= 8 and fits(h, l, mu, l+d, beta, c):
                            out.add((h, l, a, mu, d, l+d))
                    for R in range(1, l+1):
                        r = h+R
                        if r >= 3 and r+1+h+l >= 8 and mu+l-1 <= 2*(r-1)+1 and fits(h, l, mu, R, beta, c):
                            out.add((h, l, a, mu, 0, R))
                    if h >= 3 and 2*h+l+1 >= 8 and fits(h, l, mu, 0, beta, c):
                        for k in range(2, h+l+2):
                            if mu+l-1 <= 2*(h-1)+k and (k == 2 or a == C(h+1, 2) and l >= a+k-3):
                                out.add((h, l, a, mu, 0, 0))
    return sorted(out)


# ---- spaces of quadrics

def quad(h, *t):
    M = [[0]*h for _ in range(h)]
    for i, j, v in t:
        M[i][j] = M[j][i] = v
    return M


x, y, z = 0, 1, 2
FORMS = {
    (2, "xx"): [quad(2, (x, x, 1))], (2, "xx,yy"): [quad(2, (x, x, 1)), quad(2, (y, y, 1))],
    (2, "xx,xy"): [quad(2, (x, x, 1)), quad(2, (x, y, 1))],
    (2, "all"): [quad(2, (x, x, 1)), quad(2, (x, y, 1)), quad(2, (y, y, 1))],
    (3, "xy"): [quad(3, (x, y, 1))], (3, "xx"): [quad(3, (x, x, 1))],
    (3, "111"): [quad(3, (x, x, 1), (y, y, -1)), quad(3, (y, y, 1), (z, z, -1))],
    (3, "21"): [quad(3, (x, y, 1)), quad(3, (x, x, 1), (z, z, 1))],
    (3, "3"): [quad(3, (x, y, 1)), quad(3, (x, z, 1), (y, y, 1))],
    (3, "xx,yy,zz"): [quad(3, (x, x, 1)), quad(3, (y, y, 1)), quad(3, (z, z, 1))],
    (3, "xy,zz"): [quad(3, (x, y, 1)), quad(3, (z, z, 1))],
    (3, "2xy+zz,xx"): [quad(3, (x, y, 1), (z, z, 1)), quad(3, (x, x, 1))],
    (3, "xz,yz"): [quad(3, (x, z, 1)), quad(3, (y, z, 1))], (3, "xx,yy"): [quad(3, (x, x, 1)), quad(3, (y, y, 1))],
    (3, "xx,xy"): [quad(3, (x, x, 1)), quad(3, (x, y, 1))],
    (3, "xx,yy,yz"): [quad(3, (x, x, 1)), quad(3, (y, y, 1)), quad(3, (y, z, 1))]}
ORBIT = {(2, "xx"): (1, 1), (2, "xx,yy"): (2, 2), (2, "xx,xy"): (1, 2), (2, "all"): (0, 4), (3, "xy"): (4, 0),
         (3, "xx"): (2, 1), (3, "111"): (8, 0), (3, "21"): (7, 0), (3, "3"): (6, 0), (3, "xx,yy,zz"): (6, 3),
         (3, "xy,zz"): (6, 1), (3, "2xy+zz,xx"): (5, 1), (3, "xz,yz"): (4, 0), (3, "xx,yy"): (4, 2), (3, "xx,xy"): (3, 2),
         (3, "xx,yy,yz"): (5, 3)}


def orbit(h, D):
    """dimension of the GL_h-orbit of the span of D, and the number of cubics with all derivatives in D"""
    mon = list(multisets(range(h), 2))
    base = [[M[i][j] for i, j in mon] for M in D]
    L = len(mon)

    def modulo(k):
        return [[0]*(L*s)+b+[0]*(L*(k-1-s)) for s in range(k) for b in base]
    tang = []
    for i in range(h):
        for j in range(h):
            row = []
            for M in D:
                N = [[0]*h for _ in range(h)]
                for k in range(h):
                    N[i][k] += M[j][k]
                    N[k][i] += M[k][j]
                row += [N[p][q] for p, q in mon]
            tang.append(row)
    c = rank(tang+modulo(len(D)))-len(D)**2
    cub = list(multisets(range(h), 3))
    sl = [[int(tuple(sorted((i,)+p)) == t) for i in range(h) for p in mon] for t in cub]
    return c, len(cub)-(rank(sl+modulo(h))-h*len(D))


# ---- fixed actions

def algebra(h, D):
    """multiplication by x_1, ..., x_h and by a basis of J^2 on A; D = None: C[x,y]/(xy, y^2, x^4)"""
    if D is None:
        X, Y = ([[int((a, b) in s) for a in range(5)] for b in range(5)] for s in (((0, 1), (1, 3), (3, 4)), ((0, 2),)))
        X2 = [[sum(X[i][k]*X[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
        X3 = [[sum(X2[i][k]*X[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
        return [X, Y], [X2, X3]
    N = 1+h+len(D)
    E = []
    for i in range(h):
        A = [[0]*N for _ in range(N)]
        A[1+i][0] = 1
        for j in range(h):
            for a, M in enumerate(D):
                A[1+h+a][1+j] = M[i][j]
        E.append(A)
    Q = []
    for a in range(len(D)):
        A = [[0]*N for _ in range(N)]
        A[1+h+a][0] = 1
        Q.append(A)
    return E, Q


class Action:
    """P acts on K by the transposes of the given matrices and by `zeros` further letters with zero action.

    S: basis of the cocycles, first the coboundaries, then classes vanishing on all pairs with a zero letter.
    act: matrices (rows = images) of a basis of Lie S on H^2(P, K)."""
    def __init__(self, letters, zeros):
        k = self.k = len(letters[0])
        self.rho = [[list(c) for c in zip(*A)] for A in letters]+[[[0]*k for _ in range(k)] for _ in range(zeros)]
        r = self.r = len(self.rho)
        self.ix = {p: i for i, p in enumerate(combinations(range(r), 2))}
        N = self.N = k*len(self.ix)
        rho = self.rho
        eq = []
        for p, q, t in combinations(range(r), 3):
            for a in range(k):
                row = [0]*N
                for sg, e, pr in ((1, p, (q, t)), (-1, q, (p, t)), (1, t, (p, q))):
                    for b in range(k):
                        row[self.ix[pr]*k+b] += sg*rho[e][a][b]
                eq.append(row)
        Z = null(eq)
        B = []
        for q in range(r):
            for b in range(k):
                v = [0]*N
                for p in range(r):
                    if p != q:
                        for a in range(k):
                            v[self.ix[min(p, q), max(p, q)]*k+a] += (1 if p < q else -1)*rho[p][a][b]
                B.append(v)
        B = [B[i] for i in indep(B)]
        U = []
        if zeros:
            bad = [i*k+a for (p, q), i in self.ix.items() if q >= r-zeros for a in range(k)]
            for c in null([[v[j] for v in Z] for j in bad]):
                U.append([sum((c[i]*Z[i][j] for i in range(len(Z)) if c[i] != 0), fmpq(0)) for j in range(N)])
        every = B+U+Z
        ind = indep(every)
        self.b, self.S = len(B), [every[i] for i in ind]
        self.u = sum(len(B) <= i < len(B)+len(U) for i in ind)
        self.dim = len(ind)-len(B)
        self.cols = indep([list(c) for c in zip(*self.S)])
        self.inv = fmpq_mat([[v[j] for j in self.cols] for v in self.S]).inv()
        self.mat = fmpq_mat(self.S)
        eq = []
        for p in range(r):
            for i in range(k):
                for j in range(k):
                    row = [0]*(k*k+r*r)
                    for c in range(k):
                        row[i*k+c] += rho[p][c][j]
                        row[c*k+j] -= rho[p][i][c]
                    for q in range(r):
                        row[k*k+q*r+p] -= rho[q][i][j]
                    eq.append(row)
        self.group = null(eq)
        self.act = [self.induced(g) for g in self.group]

    def coords(self, w):
        v = fmpq_mat([[w[j] for j in self.cols]])*self.inv
        assert v*self.mat == fmpq_mat([w])
        return [v[0, j] for j in range(self.b, self.b+self.dim)]

    def induced(self, g):
        k, r = self.k, self.r
        D = [[0]*self.N for _ in range(self.N)]
        for (p, q), i in self.ix.items():
            for c in range(k):
                for b in range(k):
                    D[i*k+b][i*k+c] += g[c*k+b]
            for m in range(r):
                for co, pr in ((g[k*k+m*r+p], (m, q)), (g[k*k+m*r+q], (p, m))):
                    if co != 0 and pr[0] != pr[1]:
                        for c in range(k):
                            D[self.ix[min(pr), max(pr)]*k+c][i*k+c] -= co if pr[0] < pr[1] else -co
        im = self.mat*fmpq_mat(D)
        M = fmpq_mat([[im[i, j] for j in self.cols] for i in range(im.nrows())])*self.inv
        assert M*self.mat == im and all(M[i, j] == 0 for i in range(self.b) for j in range(self.b, M.ncols()))
        return [[M[i, j] for j in range(self.b, M.ncols())] for i in range(self.b, M.nrows())]

    def span(self):
        return rank([[a for row in A for a in row] for A in self.act])

    def quotient(self):
        """span of the action on H/H_0, and dim H/H_0"""
        u = self.u
        assert all(A[i][j] == 0 for A in self.act for i in range(u) for j in range(u, self.dim))
        return rank([[a for row in A[u:] for a in row[u:]] for A in self.act]), self.dim-u

    def evaluate(self, v):
        return [[sum((v[i]*A[i][j] for i in range(self.dim)), fmpq(0)) for j in range(self.dim)] for A in self.act]

    def fiber(self):
        """a point of H/H_0 with an open orbit: span of the affine functions along the fiber, and dim H_0"""
        u = self.u
        rng = random.Random(1)
        while True:
            v = [0]*u+[rng.randint(-3, 3) for _ in range(self.dim-u)]
            ev = self.evaluate(v)
            if rank([e[u:] for e in ev]) == self.dim-u:
                break
        aff = []
        for c in null([[e[j] for e in ev] for j in range(u, self.dim)]):
            def comb_(f):
                return sum((c[t]*f(t) for t in range(len(c)) if c[t] != 0), fmpq(0))
            aff.append([comb_(lambda t: ev[t][j]) for j in range(u)]
                       + [comb_(lambda t: self.act[t][i][j]) for i in range(u) for j in range(u)])
        return rank(aff), u


# ---- explicit laws

def table(n, ent):
    c = [[[0]*n for _ in range(n)] for _ in range(n)]
    for i, j, k, v in ent:
        c[i][j][k] += v
        c[j][i][k] -= v
    return c


def jacobi(c):
    n = len(c)
    ad = [fmpz_mat(c[i]) for i in range(n)]
    for i, j in combinations(range(n), 2):
        R = fmpz_mat(n, n)
        for k in range(n):
            if c[i][j][k]:
                R += c[i][j][k]*ad[k]
        if ad[j]*ad[i]-ad[i]*ad[j] != R:
            return False
    return True


def lower(c):
    n = len(c)
    cur, out = [[int(i == j) for j in range(n)] for i in range(n)], [n]
    while cur and len(out) < n+2:
        R, _, rk = fmpz_mat([[sum(v[j]*c[i][j][k] for j in range(n)) for k in range(n)] for v in cur for i in range(n)]).rref()
        cur = [[int(R[i, j]) for j in range(n)] for i in range(rk)]
        out.append(rk)
    return out


# (h, D, d): brackets of letters, ideal, phi, index j and dimensions of gamma_j at s = 0, 1
SIX = {
    (2, "xx", 1): ([(0, 2, 7, -1), (0, 3, 7, 1), (1, 3, 6, -1), (2, 3, 5, 1)], range(3, 8), [(0, 1, 3, -1), (1, 2, 7, 1)], 2, 4, 5),
    (2, "xx", 2): ([(0, 1, 8, 1), (0, 2, 7, 1), (0, 3, 8, -1), (1, 4, 7, -1), (2, 3, 6, -1), (2, 4, 5, 1), (3, 4, 5, -1)],
                   range(4, 9), [(1, 2, 4, 1), (1, 3, 4, -1)], 2, 4, 5),
    (2, "xx", 3): ([(0, 3, 8, 1), (0, 4, 9, -1), (1, 2, 8, 1), (1, 3, 7, 1), (1, 5, 8, 1), (2, 4, 6, 1), (2, 4, 7, -1),
                    (3, 4, 6, 1), (3, 5, 6, -1)], range(5, 10), [(1, 3, 5, 1)], 2, 4, 5),
    (3, "xy", 0): ([(0, 1, 7, -1), (0, 2, 6, -1), (1, 2, 5, 1), (1, 2, 6, -1)], (3, 5), [(1, 4, 5, 1)], 5, 0, 1),
    (3, "xx", 0): ([(0, 1, 6, -1), (0, 2, 5, -1), (0, 2, 7, -1), (1, 2, 5, 1), (1, 2, 6, -1)], (3, 4, 5), [(1, 6, 5, 1)], 3, 2, 3),
    (3, "xz,yz", 0): ([(0, 1, 5, -1), (0, 2, 7, 1), (1, 2, 8, 1)], (3, 6), [(2, 4, 6, 1)], 5, 0, 1)}
# (h, D, d): dim H, span of the action, (span, dim) on H/H_0, (span, dim) along the fiber
REST = {(2, "xx,yy", 3): (27, 28, None, (6, 9)), (2, "xx,xy", 2): (20, 20, None, (7, 9)), (2, "xx,xy", 3): (27, 29, None, (7, 9)),
        (2, "x^4", 3): (27, 28, None, (6, 9)), (3, "xy", 4): (41, 41, (25, 30), None), (3, "xy", 5): (51, 54, (35, 40), None),
        (3, "xx", 6): (71, 71, (53, 57), None), (3, "xz,yz", 3): (35, 31, None, None), (3, "xz,yz", 4): (44, 42, None, None),
        (3, "111", 4): (44, 44, (25, 30), None), (3, "21", 4): (44, 45, (26, 30), None), (3, "3", 4): (44, 46, (27, 30), None)}


def build(h, name, d):
    E, Q = algebra(h, FORMS.get((h, name)))
    return Action(E+(Q if d else []), d)


def explicit(key):
    br, I, phi, j, d0, d1 = SIX[key]
    F = build(*key)
    r, k, n = F.r, F.k, F.r+F.k
    law = [(p, r+b, r+a, F.rho[p][a][b]) for p in range(r) for a in range(k) for b in range(k) if F.rho[p][a][b]]+br
    w = [0]*F.N
    for p, q, e, v in br:
        w[F.ix[p, q]*k+e-r] += v
    assert rank(F.evaluate(F.coords(w))) == F.dim
    for s in (0, 1, -1):
        assert jacobi(table(n, law+[(a, b, c, s*v) for a, b, c, v in phi]))
    c = table(n, law)
    assert all(c[a][b][e] == 0 for a in range(n) for b in I for e in range(n) if e not in I)
    assert all(e in I and a not in I and b not in I for a, b, e, v in phi)
    l0, l1 = lower(c), lower(table(n, law+phi))
    assert l0[1] == k and l0[-1] == l1[-1] == 0
    assert ((l0+[0]*n)[j-1], (l1+[0]*n)[j-1]) == (d0, d1)
    print("  ", key, "dim H =", F.dim, "open orbit; lower central series", l0, "->", l1)
    return F.dim


def trivial_summand():
    """N = C[x,y]/(x^2, y^2) + C, letters x, y, xy, 0"""
    E, Q = algebra(2, [quad(2, (x, y, 1))])
    F = Action([[row+[0] for row in A]+[[0]*5] for A in E+Q], 1)

    def cocycle(p, q, a):
        w = [fmpq(0)]*F.N
        w[F.ix[min(p, q), max(p, q)]*5+a] = fmpq(1 if p < q else -1)
        return F.coords(w)
    H0 = [cocycle(p, q, 4) for p, q in combinations(range(4), 2)]+[cocycle(3, 2, 0)]
    basis = H0+[[int(i == j) for j in range(F.dim)] for i in range(F.dim)]
    B = fmpq_mat([basis[i] for i in indep(basis)])
    acts = []
    for A in F.act:
        M = B*fmpq_mat(A)*B.inv()
        assert all(M[i, j] == 0 for i in range(7) for j in range(7, F.dim))
        acts.append([M[i, j] for i in range(7, F.dim) for j in range(7, F.dim)])
    got = F.dim, len(F.group), rank(H0), rank(acts)
    print("trivial summand: dim H, dim S, dim H_0, span on H/H_0 =", got)
    assert got == (12, 15, 7, 4)


if __name__ == "__main__":
    L = numbers()
    high = {(t[:4], t[4], t[5]) for t in L if t[1] > t[2]}
    print("one-dimensional center:", len(L), "lists; l > a:", sorted({t[0] for t in high}))
    assert {t[0] for t in high} == {(2, 2, 1, 3), (3, 2, 1, 5), (3, 3, 2, 4)}
    assert {t[1:] for t in high if t[0][0] == 2} == {(0, 1), (2, 4), (3, 5)} and max(t[2] for t in high) <= 7
    big = {t for t in L if t[1] == t[2] and t[0] >= 4}
    assert {(t[0], t[1], t[3]) for t in big} == {(4, 3, 7), (4, 4, 6), (4, 5, 5)} and {1, 10} <= {t[5] for t in big} <= set(range(1, 11))
    low = [t for t in L if t[1] == t[2] and t[0] <= 3]
    small = sorted({(t[0], t[1], t[3]) for t in low})
    print("l = a, h <= 3:", small)
    assert small == [(2, 1, 3), (2, 1, 4), (2, 2, 3), (2, 3, 3), (3, 1, 5), (3, 1, 6), (3, 2, 4), (3, 2, 5), (3, 3, 4)]
    beta33 = [c for c in range(9) for t in low if t[:2] == (3, 3) and fits(3, 3, 4, t[5], 6, c)]
    assert max(beta33) == 4
    fam = set()
    for (h, name), D in FORMS.items():
        c, m3 = orbit(h, D)
        assert (c, m3) == ORBIT[h, name]
        l = len(D)
        mu = C(h+1, 2)-l+m3
        beta = max((h**3-h)//3-h*l+m3+max(0, l*C(h, 2)-h*C(h, 3)+C(h, 4)), mu-1+(2 if h == 3 else 0))
        fam |= {(h, name, t[4], t[5]) for t in low if (t[0], t[1], t[3]) == (h, l, mu) and fits(h, l, mu, t[5], beta, c)}
    line = (2, "xx,xy", 0, 1)
    assert line in fam and all(d or not R for h, name, d, R in fam-{line})
    fam = {t[:3] for t in fam-{line}} | {(2, "x^4", 3)}
    print("families with a fixed action:", len(fam))
    assert fam == set(SIX) | set(REST) and len(fam) == 18
    dims = [explicit(key) for key in SIX]
    assert dims == [9, 14, 20, 6, 8, 5]
    for key, (dim, span, quo, fib) in REST.items():
        F = build(*key)
        got = F.dim, F.span(), F.quotient() if quo else None, F.fiber() if fib else None
        print("  ", key, "dim H, span, quotient, fiber:", got)
        assert got == (dim, span, quo, fib)
        assert span < dim or quo and quo[0] < quo[1] or fib and fib[0] < fib[1]
    trivial_summand()
