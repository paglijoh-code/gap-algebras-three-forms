"""Two-dimensional center, more letters than dim J/J^2 (r > h): the finite lists of numbers.

Notation of the paper: h = dim J/J^2 = w+i (w active, i inactive letters), l = dim J^2, v = dim J^2 N,
u = dim JN/J^2N, q = general rank of the pencil, R = r-h, d = dim C_g(K)/K, mu and beta = first two Betti numbers.
Integers only."""
from math import comb


def C(n, k):
    return comb(n, k) if n >= k >= 0 else 0


def lower(h, w, i, u, q, v):
    """M of the paper and the lower bound for beta"""
    p = w-q
    M = w*u-2*C(w, 2)+4*C(p, 2)
    F = C(w, 2)*u-2*C(w, 3)+5*C(p, 3)
    J0 = max(h*(h-1-u)+v, 4*C(p, 2)+i*(2*w-u)+2*C(i, 2))
    return M, J0+max(F, 0)+i*max(M, 0)-h*v


def frame(w, u, q):
    """largest dimension of the group of pairs on W and Y fixing the pencil"""
    a = (w-q)+(u-q)
    return q*q-a*(q-a)


def shapes(H, H0=1):
    for l in (1, 2):
        for v in range(1, 2*l+1):
            imin = 3*l if v == 2*l else (2 if (l, v) == (2, 3) else 0)
            for i in range(imin, 2*v-l+1):
                for w in range(max(1, H0-i), H-i+1):
                    for u in range((w+1)//2, 2*w+1):
                        for q in range((max(w, u)+1)//2, min(w, u)+1):
                            if q == u and v > l or (w-q)+(u-q) > q:
                                continue
                            yield w+i, w, i, l, v, u, q


def rows(H, H0=1):
    """set of (h, i, l, R, d, v, u, q, mu, upper bound for beta, higher class possible) with H0 <= h <= H"""
    out = set()
    for h, w, i, l, v, u, q in shapes(H, H0):
        if h < 2:
            continue
        a = 2*h-u
        M, lo = lower(h, w, i, u, q, v)
        N = 2+u+v
        top = frame(w, u, q)+min(u*v, w*(i+l))+2*N
        for mu in range(max(h+1, a, a+M-v), h+min(h, q+1)+2-l):
            low = max(mu-2, lo)
            high = l == 2 and v >= 2 and mu >= a+M-v+1
            for R, d in [(R, 0) for R in range(1, l+1)]+[(l+d, d) for d in range(1, mu-a+1)]:
                r = h+R
                if r+N < 8 or mu+l > h+1+min(h, q+1, r-2):
                    continue
                up = top+(r*d if d else -r*(l-R))-R*mu-R*(R-1)-h-l
                if low <= up:
                    out.add((h, i, l, R, d, v, u, q, mu, up, high))
    return out


def higher(S):
    """rows with J^3 != 0 that satisfy the bounds of the lemma on a nonzero cube; c = 0 or c != 0"""
    out = set()
    for h, i, l, R, d, v, u, q, mu, up, high in S:
        if not high:
            continue
        if v != 2:
            out.add((h, i, R, d, v, u, q, mu))
            continue
        for c in (0, 1):
            m = (h-1)*(u-h+2)+(1+C(h-u+2, 2) if c else max(2, 1+C(h-u+1, 2)))
            b = h*(h-3)*(u+4)//2+u+2+mu-2*C(h, 3)-(h-1)*(h-2)-c*(h-1)
            if mu >= m and b <= up:
                out.add((h, i, R, d, v, u, q, mu))
    return out


if __name__ == "__main__":
    S = rows(87)
    print("rows with d = 0:", sum(x[4] == 0 for x in S), " with d > 0:", sum(x[4] > 0 for x in S), " largest h:", max(x[0] for x in S))
    assert (sum(x[4] == 0 for x in S), sum(x[4] > 0 for x in S), max(x[0] for x in S)) == (85, 54, 6)
    assert all(x[5] == 2 or (x[0], x[1], x[5], x[6], x[8]) == (3, 2, 3, 2, 4) for x in S if x[10])
    five = sorted(higher(S))
    print("J^3 != 0: (h,i,R,d,v,u,q,mu) =", *five)
    assert all(x[3] == 0 for x in five) and {(x[0], x[5]-x[0], x[7]-x[0]) for x in five if x[4] == 2} == {(2, -1, 1), (3, -1, 1), (4, -1, 1)}
