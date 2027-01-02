"""Minimal generators (R = d = 0): lists of integers satisfying the inequalities of the paper.

Notation: z = dim Z(g), r = number of letters, i = inactive letters, w = r-i, u = dim Y, v = dim J^2 N, l = dim J^2,
s = mu-r-z+1, kap = s+u-(z-1)(r-1), q = general rank, k = dim N/SN for a general hyperplane S, nu = least order of a
relation of A, b = dim K/[g,K], t = rank of the torus.  high = 1: J^3 != 0;  high = 0: J^3 = 0.
many()  : z >= 4, r <= 19          large() : z = 2, 16 <= r <= 79
rows()  : z = 3, r <= 46 and z = 2, r <= 15."""
from fractions import Fraction
from functools import lru_cache
from math import comb
from multiprocessing import Pool
import numpy as np


def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0


@lru_cache(None)
def pencils(w, u, q):
    """(C0, k2, k3, eps_plus, delta, eta) for all block data of a pencil W -> Y of general rank q"""
    rho, sig = w-q, u-q
    out = set()
    for ep in range(rho, q+1) if rho else (0,):
        for em in range(sig, q-ep+1) if sig else (0,):
            de = q-ep-em
            for eta in range(C(de, 2)+1):
                C0 = (rho+sig)*(q+1)-q+2*de+2*eta
                k2 = max(2*C(rho, 2)+max(rho-1, 0)*ep+rho*de+eta, 2*C(w, 2)-w*u+(sig+1)*(em+de)+eta)
                k3 = 2*C(rho, 3)+C(max(rho-1, 0), 2)*ep+C(rho, 2)*de+rho*eta
                out.add((C0, k2, k3, ep, de, eta))
    return sorted(out)


@lru_cache(None)
def triples(w, u, q):
    """the same for z = 3, from a general pair of vectors of X"""
    out = set()
    for w0 in range((w+q+1)//2, w+1):
        for u0 in range((u+q+1)//2, u+1):
            if (w0-q)+(u0-q) > q:
                continue
            o = w-w0
            for C0, k2, k3, *_ in pencils(w0, u0, q):
                k1 = 2*w0-u0
                K2 = k2+o*k1+2*C(o, 2)
                K3 = k3+o*k2+C(o, 2)*k1+2*C(o, 3)
                out.add((min(C0+w*o+u*(u-u0), w*w, u*u), max((3*K2+1)//2, 3*C(w-q, 2)),
                         max((3*K3+1)//2, 3*C(w-q, 3)), 0, 0, 0))
    return sorted(out)


def visible(rho, sig, ep, de, q, i):
    """bound for the number of blocks and the rank of the restricted pencil, z = 2"""
    if i:
        return min(q, rho+sig+de)
    if rho == 0:
        return min(q-1, sig+1+max(de-1, 0))
    return min(q, sig+de+ep) if rho == 1 else min(q, rho-1+sig+de)


def fits(z, r, l, s, u, v, w, q, kap, v2, k, t0):
    """the block data that pass the bounds for mu and beta"""
    i = r-w
    rho = w-q
    N = z+u+v
    base = z*C(r, 2)-r*(u+v)

    def low(k2, k3):
        M = max(0, w*u-z*C(w, 2)+k2)
        F = max(0, C(w, 2)*u-z*C(w, 3)+k3)
        return M, max(r-1+s, base+max(v, M)+F+i*M)
    M, lo = low(z*C(rho, 2), z*C(rho, 3))
    if M > kap+v2 or lo > r*r+z*N-r-l:          # a weaker test, only to save time
        return []
    out = []
    for C0, k2, k3, ep, de, eta in (pencils if z == 2 else triples)(w, u, q):
        M, lo = low(k2, k3)
        if M > kap+v2:
            continue
        C1 = min(u*v, w*(i+l))
        if z == 2:
            if k == 2 and t0-1 > visible(rho, u-q, ep, de, q, i):
                continue
            C1 = min(C1, (u-ep)*v+ep*(i+l-(v if q == u else (v+1)//2)))
            if i == 0 and q == u and v == l and eta == 0:
                C1 = min(C1, v)
            C1 -= de > 0
            if s == 0:
                lo = max(lo, C(r+1, 3))
        if lo <= min(r*r, C0+C1-r*l)+z*N-r-l:
            out.append((ep, q-ep-de, de, eta, M))
    return out


def rows(z, r, high):
    """dict (r,i,l,s,u,v,q,b,k,nu) -> block data"""
    out = {}
    m = r-1
    p = C(r, 2)
    for nu in (2, 3):
        for u in range(1, z*r+1):
            for k in range(z, min(nu*z, z+(nu-1)*(u//r))+1):
                for l in range(max(1+high, (nu-2)*C(r+1, 2)), m+k):
                    for v in range(1+high, z*l+1):
                        N = z+u+v
                        if r+N < 8 or z*p-r*(u+v)+v+p*u-z*C(r, 3) > r*r+z*N-r-l:
                            continue
                        for s in range(max(0, (z-1)*m-u), m+k-l):
                            kap = s+u-(z-1)*m
                            g = max(0, s+l-m)
                            v2 = v-high
                            if k < g+1 or k+(m-1)*(g+1) > nu*(m+s) or r*u-z*p > kap+v2:
                                continue
                            if k > z and C(r+1, 2) > kap+v2 or k == z and l-high < r and v > (z-g)*l:
                                continue
                            for w in range((u+z-1)//z, r+1):
                                i = r-w
                                if i+l > z*v or i and k > z:
                                    continue
                                t0 = s+l
                                if v == z*l:
                                    t0 = max(t0, s+z*z*l-i)
                                if v == z*l-1:
                                    e0 = (z*z-z+1)*l-z
                                    t0 = max(t0, s+(min(e0, 2*z*z-z-2+l) if l > 1 else e0)-i)
                                for q in range((max(w, u)+z-1)//z, min(w, u)+1):
                                    top = min(m+k-1, q+z-1) if k == z else m+k-1
                                    if q == u and v > l or t0 > top:
                                        continue
                                    v2 = min(v-high, (z*l-v)//(z-1)+z*C(u-q+1, 2))
                                    data = fits(z, r, l, s, u, v, w, q, kap, v2, k, t0)
                                    if not data:
                                        continue
                                    c = 1+high
                                    while C(c+1, 2) < l:
                                        c += 1
                                    for b in range(2 if high else max(2, v), min(p, N-1)+1):
                                        if z == 2 and s == 0 and b != r-1:
                                            continue
                                        d1 = z*p+kap-max(m+u, r*u-v2)
                                        t1 = max(t0, s+max(0, z*b-d1)-r+c)
                                        j = max(j for j in range(m+1) if p-C(r-j, 2) <= b)
                                        if t1 <= min(top, m-1+nu*j):
                                            out[r, i, l, s, u, v, q, b, k, nu] = data
    return out


def run(z, high, R):
    with Pool() as P:
        out = {}
        for D in P.starmap(rows, [(z, r, high) for r in range(R, 2, -1)], 1):
            out.update(D)
    return out


def reasons(z, x):
    """for a row with J^3 != 0: the argument that excludes it, for each possible a2 = dim J^2/J^3"""
    r, i, l, s, u, v, q, b, k, nu = x
    kap = s+u-(z-1)*(r-1)
    res = set()
    for a2 in range(1, l):
        v2min, v2max = max(1, v-z*(l-a2)), min(v-1, z*a2)
        if v2min > v2max:
            continue
        if kap == 0 and a2 == 1 and b < u:
            res.add("one quadric")
        elif kap == 0 and a2 == 2 and v2min > z:
            res.add("two quadrics")
        elif k == z and nu == 2 and s+l >= r and b < 2*r-3 and a2 < r and (z == 2 or b-1 > max(3, 2*l-v)):
            res.add("block")
        elif (z, k, r, nu) == (3, 4, 3, 2) and s+l == 5 and a2 < r:
            res.add("four characters")
        else:
            res.add("open")
    return res


def count4(z, r, u, v, e):
    """class four, C and gamma fixed: values c of dim span of the rows of C that are not excluded"""
    N = z+u+v
    p = C(r, 2)
    G = z*z+z*u+z*v+u*v+r*N
    o = r-1 if v < p else 0
    return [c for c in range(1, u+1) if r*r-o+u*(u-c)+G
            - (z*r*(u+v)+(z+u)*p-z*C(r, 3)-z*min(r*c, v*p)) >= r+N+e]


def many(r):
    """z >= 4"""
    m = r-1
    p = C(r, 2)
    out = []
    for nu in (2, 3):
        for s in range((nu+1)*m-1):
            for l in range(max(1, (nu-2)*C(r+1, 2)), (nu+1)*m-s):
                for z in range(4, nu*(m+s)+1):
                    if (z-2)*p > r*s+z*l:
                        continue
                    g = max(0, s+l-m)
                    for u in range(max(1, (z-1)*m-s), r*z+1):
                        k = min(nu*z, z+(nu-1)*(u//r), nu*(m+s)-(m-1)*(g+1))
                        if k < max(z, g+1) or s+l > m+k-1:
                            continue
                        kap = s+u-(z-1)*m
                        for v in range(1, z*l+1):
                            N = z+u+v
                            if r*u-z*p > kap+v or p*(z+u)-r*(u+v)+v-z*C(r, 3) > r*r+z*N-r-l:
                                continue
                            c = 1
                            while C(c+1, 2) < l:
                                c += 1
                            for b in range(2, min(p, N-1)+1):
                                t = max(s+l, s+z*z*l-r if v == z*l else 0, s+max(0, z*b-(z*p+kap-max(m+u, r*u-v)))-r+c)
                                j = max(j for j in range(m+1) if p-C(r-j, 2) <= b)
                                if t <= min(m+k-1, m-1+nu*j):
                                    out.append((r, z, l, s, u, v, b, k, nu))
    return out


def large():
    """z = 2, 16 <= r <= 79, u <= 39: number of comparisons and the smallest gap"""
    n, best = 0, None
    for r in range(16, 80):
        for u in range(1, 40):
            for q in range((u+1)//2, min(r, u)+1):
                l = q+u-r+2 if u < r else r+2
                if l < 1:
                    continue
                v = l if q == u else 2*l
                for w in range(max(q, (u+1)//2), min(r, 2*q)+1):
                    rho, sig, i = w-q, u-q, r-w
                    de = q-rho-sig
                    if de < 0:
                        continue
                    eta = np.arange(C(de, 2)+1)
                    M = np.maximum(0, w*u-2*C(w, 2)+4*C(rho, 2)+eta)
                    F = np.maximum(0, C(w, 2)*u-2*C(w, 3)+5*C(rho, 3)+rho*eta)
                    low = r*(r-1)-r*(u+v)+v+F+i*M
                    up = np.minimum(r*r, (rho+sig)*(q+1)-q+2*de+2*eta+w*i)+2*(2+u+v)-r-l
                    gap = int((low-up).min())
                    n += 1
                    if best is None or gap < best:
                        best = gap
    return n, best


def polynomials():
    """the identities and inequalities used for large r"""
    for r in range(20, 40):                         # z = 4; both sides are polynomials of degree <= 3 in r, 1 in a
        for a in range(3):
            l, u, v, x = a+1, 2*r-8+a, 4*(a+1), r-14
            left = C(r, 2)*(4+u)-r*(u+v)+v-4*C(r, 3)-(r*r+4*(4+u+v)-r-l)
            assert left == a*(Fraction(x*x+17*x, 2)+6)+Fraction(x**3, 3)+10*x*x+Fraction(245*x, 3)+103
    for a in range(5):                              # z = 2, r >= 80; degree 3 in a
        u = 40+a
        assert 2*(u**3-4*u)-3*(5*u+3)**2-24*(4*u+6) == 2*a**3+165*a*a+3406*a+69
    for u in range(5):                              # z = 2, w = u+a; degree 3 in u and a
        for a in range(5):
            w = u+a
            L = Fraction(w*(w-1)*u, 2)-Fraction(w*(w-1)*(w-2), 3)+Fraction(5*a*(a-1)*(a-2), 6)
            assert L == Fraction(u**3, 6)-Fraction(a*a*(u-a), 2)+Fraction(u*u+3*a*(u-a), 2)-Fraction(2*u, 3)+a


if __name__ == "__main__":
    polynomials()
    with Pool() as P:
        A = sum(P.map(many, range(19, 2, -1), 1), [])
    print("z >= 4, r <= 19:", len(A), "rows")
    assert not A
    n, gap = large()
    print("z = 2, 16 <= r <= 79:", n, "comparisons, smallest gap", gap)
    assert (n, gap) == (124645, 29)

    S = run(3, 1, 46)
    why = {}
    for x in S:
        why.setdefault("+".join(sorted(reasons(3, x))), []).append(x)
    print("z = 3, J^3 != 0:", len(S), "rows, r <=", max(x[0] for x in S), {a: len(b) for a, b in sorted(why.items())})
    assert len(S) == 204 and max(x[0] for x in S) == 9 and all("open" not in a for a in why)
    S = run(3, 0, 46)
    left = sorted({(x[0], x[2], x[3], x[4], x[5], x[7]) for x in S if count4(3, x[0], x[4], x[5], x[0]-1+x[3]+x[2])})
    print("z = 3, J^3 = 0:", len(S), "rows, r <=", max(x[0] for x in S), "left (r,l,s,u,v,b):", left)
    assert len(S) == 297 and max(x[0] for x in S) == 9
    assert left == [(3, 1, 2, 2, 1, 2), (4, 2, 2, 4, 3, 3), (5, 2, 3, 5, 3, 4), (5, 2, 3, 5, 4, 4)]

    S = run(2, 1, 15)
    left = {x: S[x] for x in S if "open" in reasons(2, x)}
    print("z = 2, J^3 != 0:", len(S), "rows, left:", len(left))
    for x in sorted(left):
        print("   (r,i,l,s,u,v,q,b,k,nu) =", x, "(eps+,eps-,delta,eta,M):", left[x])
    assert len(S) == 30
    assert {x[:8]: left[x] for x in left} == {
        (3, 0, 2, 0, 2, 2, 2, 2): [(1, 0, 1, 0, 1)], (3, 2, 2, 0, 2, 3, 1, 2): [(0, 1, 0, 0, 2)],
        (4, 0, 2, 1, 3, 2, 3, 3): [(2, 0, 1, 0, 1), (1, 0, 2, 0, 2)], (4, 1, 3, 0, 3, 4, 2, 3): [(1, 1, 0, 0, 3)],
        (4, 0, 3, 0, 4, 4, 3, 3): [(1, 2, 0, 0, 4), (2, 1, 0, 0, 4)]}
    S = run(2, 0, 15)
    print("z = 2, J^3 = 0:", len(S), "rows, r <=", max(x[0] for x in S))
    assert len(S) == 97 and max(x[0] for x in S) == 6
