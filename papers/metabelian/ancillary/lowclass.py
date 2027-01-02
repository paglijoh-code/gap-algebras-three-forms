"""Class at most three, and the explicit lines of laws in Sections 4 to 6 of the paper.

Letters: r, w, z are the dimensions of the three layers, s and t the ranks of F, c = w-s, d = r-t.
Integers and rational numbers only; the Jacobi identity is checked with indeterminates."""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb as C
import sympy as sp


def kmin(t, s, z):
    return max(0, s*t-z*C(t, 2))


def tests(r, w, z, t, s, k, refined=False):
    """the elementary bounds and the necessary conditions, except the test for a fixed pair (B, F)"""
    d, c, L, J = r-t, w-s, C(r, 2), C(r, 3)
    if s > L-C(d, 2):
        return False
    tau = max(0, z*(L-w)-r*s+t+k, z*(C(d, 2)-c))
    if w*(L-w)-r*r+z*(r*w-J-z)+tau > 0:
        return False
    mid = s*t if refined else z*C(t, 2)
    if t*d+s*c+s*t*z+w*L-z*C(t, 3)-d*mid-s*C(d, 2)-r*r-w*w-z*z+tau > 0:
        return False
    p = 0 if w < r-1 else 2*w//r
    return r*(z+c)+t+k <= 3*r+w+z-2+p+z//r and r*(z-1)+C(w, 2) <= w*L+(0 if r == 3 else J)


def box(zs, rs):
    """{(r,w,z): pairs (t,s)} and the number of triples"""
    out, n = {}, 0
    for r in rs:
        for w in range(1, C(r, 2)+1):
            for z in range(2, min(r*w, (3*r+2*w-2)//(r-2))+1):
                if z not in zs:
                    continue
                n += 1
                if w*(C(r, 2)-w)-r*r+z*(r*w-C(r, 3)-z) > 0 or r+w+z < 7:
                    continue
                for t in range(1, min(r, z*w)+1):
                    for s in range(1, min(w, z*t)+1):
                        if z <= s*t and t <= z*s and tests(r, w, z, t, s, kmin(t, s, z)):
                            out.setdefault((r, w, z), []).append((t, s))
    return out, n


def three():
    left = 0
    for t in range(1, 62):
        for a in range(-2, 2*t+1):
            s = t+a
            if s < 1 or s*t < 3 or s > 3*t or t > 3*s:
                continue
            top = s+4+(-(t-1)//3)-t
            for e in range(3, 4*t+20):
                r = s+e
                d = r-t
                if r < 6 or d < 0:
                    continue
                for k in range(kmin(t, s, 3), top+1):
                    L = C(r, 2)
                    tau = max(0, 3*(L-s)-r*s+t+k, 3*C(d, 2))
                    if tau > r*d+min(s*s, t*t)+9 or s > L-C(d, 2) or s*(L-s)-r*r+3*(r*s-C(r, 3)-3)+tau > 0:
                        continue
                    mid = s*t if k == 0 else 3*C(t, 2)
                    left += t*d+3*s*t+s*L-3*C(t, 3)-d*mid-s*C(d, 2)-r*r-s*s-9+tau <= 0
    print("z = 3, r >= 6: cases left", left)
    assert left == 0
    out, n = box(range(5, 200), range(3, 40))
    print("z >= 5, r < 40:", n, "triples, left", out)
    assert (n, out) == (140102, {})
    out, n = box((3, 4), range(3, 6))
    print("z = 3, 4, r <= 5: left", out)
    assert out == {(5, 2, 3): [(3, 2)]}
    assert not tests(5, 2, 3, 3, 2, 0, True) and not any(tests(5, 2, 3, 3, 2, k) for k in range(1, 7))


def two():
    def low(x0, x1):
        """lower bound for G - 1/200 on [x0, x1]"""
        eta = max(Fr(0), (1-3*x1)/(6*x1))
        return eta*(eta+x0)+x0*x0-max((1-x0)*(1-2*x0)/3, (1-2*x0)**2/2)-Fr(1, 200)
    assert all(low(Fr(i, 40000), Fr(i+1, 40000)) > 0 for i in range(1000, 20000))
    bad = 0
    for t in range(2, 1000):
        for s in range((t+1)//2, 2*t+1):
            m, d = t-s, max(0, 8-t)
            co = (t-1)*(s-t+1)+1
            rest = 6*(-s*s-4)+3*s*(t*t+t-4)-2*t*(t-1)*(t-2)               # 6 M = 6 co d + rest
            if co > 0:
                bad += 6*co*d+rest <= 0
                continue
            if co == 0 or 6*co*d+rest > 0:
                if co == 0:
                    bad += rest <= 0
                    continue
                d = -(-rest//(-6*co))
            assert 6*co*d+rest <= 0
            bad += 6*(d*(d+m-1)+m*m-2*s-4)-max(2*s*(s-m), 3*(s-m)**2) <= 0
    print("z = 2, r >= 8, t < 1000: cases left", bad)
    assert bad == 0
    out, n = box((2,), range(3, 8))
    print("z = 2, r <= 7: left", out)
    assert out == {(3, 2, 2): [(2, 1), (2, 2), (3, 2)], (4, 1, 2): [(2, 1)], (4, 2, 2): [(2, 2), (3, 2), (4, 2)],
                   (5, 1, 2): [(2, 1)], (5, 2, 2): [(1, 2), (2, 2), (3, 2), (4, 2)], (6, 1, 2): [(2, 1)],
                   (6, 2, 2): [(1, 2), (2, 2), (3, 2), (4, 2)], (7, 1, 2): [(2, 1)], (7, 2, 2): [(1, 2), (3, 2), (4, 2)],
                   (7, 3, 2): [(5, 3), (6, 3)]}


class Law:
    """a law given by {(i, j): {k: coefficient}}, each pair in one order only"""
    def __init__(self, n, br):
        self.n, self.c = n, {}
        for (i, j), v in br.items():
            assert (i, j) not in self.c
            self.c[i, j] = {k: sp.sympify(x) for k, x in v.items()}
            self.c[j, i] = {k: -x for k, x in self.c[i, j].items()}

    def ad(self, i, v):
        """[e_i, v]"""
        out = {}
        for j, x in v.items():
            for k, y in self.c.get((i, j), {}).items():
                out[k] = out.get(k, 0)+x*y
        return out

    def jacobi(self):
        for i, j, k in combinations(range(self.n), 3):
            tot = {}
            for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
                for m, x in self.ad(a, self.c.get((b, c), {})).items():
                    tot[m] = tot.get(m, 0)+x
            if any(sp.expand(x) != 0 for x in tot.values()):
                return False
        return True

    def lower(self, sub):
        """dimensions of the lower central series at a point"""
        L = Law(self.n, {})
        L.c = {p: {k: x.subs(sub) for k, x in v.items()} for p, v in self.c.items()}
        cur, out = [{i: 1} for i in range(self.n)], [self.n]
        while cur and len(out) < self.n+2:
            M = sp.Matrix([[w.get(k, 0) for k in range(self.n)] for w in (L.ad(i, v) for i in range(self.n) for v in cur)])
            cur = [{k: x for k, x in enumerate(row) if x != 0} for row in map(list, M.rowspace())]
            out.append(len(cur))
        return out


def lines():
    s, a, b, g, e, f, h, i, c = sp.symbols("s alpha beta gamma epsilon phi chi iota c")
    at = {a: 2, b: 3, g: 5, e: 3, f: 5, h: 7, i: 2, c: 4}
    # type (3,2,2): X, Y1, Y2, A1, A2, C1, C2
    br = {(0, 1): {3: 1}, (0, 2): {4: 1}}
    act = {(1, 3): {5: 1}, (2, 4): {6: 1}, (0, 3): {6: 1}, (0, 4): {5: 1}}
    for v, al in enumerate((-2, 1, 1)):
        for A in (3, 4):
            D = dict(act.get((v, A), {}))
            D[3], D[4] = s*al, -s*al
            br[v, A] = D
        br[v, 5] = {5: s*al, 6: s*al}
        br[v, 6] = {5: -s*al, 6: -s*al}
    T = [("type (3,2,2)", Law(7, br), [7, 4, 2, 0], [7, 4, 3, 2, 1, 0])]
    # one-dimensional layers, p = 0, m = 5: e1..e7
    br = {(0, j): {j+1: 1} for j in range(1, 6)}
    br.update({(1, 2): {4: a, 5: b, 6: g}, (1, 3): {5: a, 6: b}, (1, 4): {6: a-s}, (2, 3): {6: s}})
    T.append(("one-dimensional layers, p = 0", Law(7, br), [7, 5, 4, 3, 2, 1, 0], None))
    # one-dimensional layers, p = 1, m = 4: x, u, y, e3..e6
    br = {(0, 2): {3: 1}, (0, 3): {4: 1}, (0, 4): {5: 1}, (0, 5): {6: 1}, (2, 3): {6: a}, (1, 2): {4: 1, 5: b, 6: g},
          (1, 3): {5: 1, 6: b}, (1, 4): {6: 1-s*a}, (1, 0): {2: -s}}
    T.append(("one-dimensional layers, p = 1", Law(7, br), [7, 4, 3, 2, 1, 0], [7, 5, 4, 3, 2, 1, 0]))
    # dimension seven: x, y, z, a, b, c, d, with ad y + s E, E x = z, E b = -iota c, E c = -epsilon d
    br = {(0, 1): {3: 1, 2: -s}, (1, 2): {4: 1}, (0, 3): {5: 1}, (0, 5): {6: 1}, (0, 4): {6: e}, (2, 3): {6: -e},
          (1, 3): {6: f}, (1, 4): {6: h, 5: -s*i}, (1, 5): {6: -s*e}, (2, 4): {6: i}}
    T.append(("dimension seven", Law(7, br), [7, 4, 2, 1, 0], [7, 4, 3, 2, 1, 0]))
    for name, law, l0, l1 in T:
        assert law.jacobi(), name
        x0, x1 = law.lower({s: 0, **at}), law.lower({s: 1, **at})
        print(name, "lower central series at s = 0, 1:", x0, x1)
        assert x0 == l0 and (l1 is None or x1 == l1)


if __name__ == "__main__":
    three()
    two()
    lines()
