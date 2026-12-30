"""Exact certificates for the two three-forms of the paper.

Every inequality is checked in integers or Gaussian integers. Floating-point
numbers only propose centers and approximate inverses, which are then rounded.
Needs Python 3.10 or later with sympy, mpmath and numpy.

  python verify.py     certificates for Proposition 5.2 (and the ties of Remark 3.1)
  python degree.py     the count of 21 complex critical planes
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm, prod
from pathlib import Path

import mpmath as mp
import numpy as np
from sympy import Matrix
from sympy.polys.domains import ZZ_I

data = Path(__file__).resolve().parent

if not __debug__:
    raise SystemExit("Enable assertions")

triples = list(combinations(range(7), 3))
Z = 2**230  # graph denominator
P = 2**80   # approximate inverse denominator


MATE = (1087,0,0,1,0,0,0,0,1,952,0,5,2,0,-913,0,0,0,0,0,
        950,0,0,799,0,1,0,943,-1136,0,-2,0,0,3,0)


def pair_data():
    t = [Fraction(5, 18), Fraction(4, 13), Fraction(7, 11)]
    c = [(1-x*x)/(1+x*x) for x in t]
    s = [2*x/(1+x*x) for x in t]
    b = np.array([[-52, -14, 10], [18, -57, 29], [-18, -15, 424]],
                 dtype=object) * Fraction(1, 100)
    return c, s, Fraction(53, 50), b


def pair_tensor(c, s, k, b):
    """Axes p1,p2,p3,r1,r2,r3,n. Positive frames p and q_i=c_i p_i+s_i r_i."""
    w = np.zeros((7, 7, 7), dtype=object)

    def put(i, j, l, v):
        for x, y, z in [(i, j, l), (j, l, i), (l, i, j)]:
            w[x, y, z] = v
            w[x, z, y] = -v

    put(0, 1, 2, 1)
    put(3, 4, 5, (k*(1-sum(x*x for x in c))+2*prod(c))/prod(s))
    for i in range(3):
        j, l = (i+1) % 3, (i+2) % 3
        put(i, j+3, l+3, (k*c[i]-c[j]*c[l])/(s[j]*s[l]))
    for i, j in product(range(3), repeat=2):
        put(6, i, j+3, b[i, j]/s[j])
        if i < j:
            put(6, i+3, j+3, (c[j]*b[j, i]-c[i]*b[i, j])/(s[i]*s[j]))
    return w


def tensor_of(coeffs):
    w = np.zeros((7, 7, 7), dtype=object)
    for (i, j, k), a in zip(triples, coeffs, strict=True):
        w[i, j, k] = w[j, k, i] = w[k, i, j] = a
        w[i, k, j] = w[k, j, i] = w[j, i, k] = -a
    return w


def law(name):
    if name == "inverted":
        return pair_tensor(*pair_data())
    assert name == "ordered"
    return tensor_of([Fraction(a, 1000) for a in MATE])


def minor_terms(pivot):
    """Columns in the pivot triple form I, the rest are 12 variables."""
    outside = [j for j in range(7) if j not in pivot]
    for k, cols in enumerate(triples):
        for c in permutations(cols):
            if any(j in pivot and j != pivot[i] for i, j in enumerate(c)):
                continue
            sign = (-1)**sum(a > b for a, b in combinations(c, 2))
            yield k, sign, tuple(-1 if j in pivot else 4*i + outside.index(j)
                                 for i, j in enumerate(c))


def evaluate(terms, z, one, w):
    """Value, gradient and second partials, all normalized at common scales."""
    m = np.zeros(35, dtype=object)
    d = np.zeros((35, 12), dtype=object)
    dd = np.zeros((35, 12, 12), dtype=object)
    for k, sign, t in terms:
        u = [one if i < 0 else z[i] for i in t]
        m[k] += sign*prod(u)
        for a, i in enumerate(t):
            if i >= 0:
                d[k, i] += sign*one*u[a-1]*u[a-2]
                for b, j in enumerate(t):
                    if j >= 0 and a != b:
                        dd[k, i, j] += sign*one*one*u[3-a-b]
    dd = dd.reshape((35, 144))
    n, dn, hn = w@m, w@d, (w@dd).reshape((12, 12))
    g, dg = m@m, 2*(m@d)
    hg = 2*((m@dd).reshape((12, 12)) + d.T@d)
    f = dn*(2*g) - dg*n
    jac = hn*(2*g) + 2*np.outer(dn, dg) - np.outer(dg, dn) - hg*n
    b = hn*(2*n*g) - hg*(n*n) + np.outer(dn, dn)*(2*g)
    return m, n, g, f, jac, b


def numerics(terms, seed, coeffs):
    """Untrusted Newton refinement, then quantize center and inverse."""
    def quantize(c, scale):
        return ZZ_I(int(mp.nint(c.real*scale)), int(mp.nint(c.imag*scale)))

    with mp.workprec(300):
        z = np.array([mp.mpc(x, y)/10**14 for x, y in seed], dtype=object)
        w = np.array([mp.mpf(c.numerator)/c.denominator for c in coeffs], dtype=object)
        for _ in range(6):
            _, _, _, f, jac, _ = evaluate(terms, z, 1, w)
            inverse = mp.inverse(mp.matrix(jac.tolist()))
            delta = inverse*mp.matrix(f.tolist())
            if max(abs(x) for x in delta) < mp.mpf(2)**-245:
                break
            z = z - np.array(list(delta), dtype=object)
        center = [quantize(x, Z) for x in z]
        k = np.array([[quantize(x, P) for x in row]
                      for row in inverse.tolist()], dtype=object)
        return center, k


def size(a):
    return abs(a.x) + abs(a.y)


def row_norm(matrix):
    return max(sum(size(a) for a in row) for row in matrix)


def negatives(matrix):
    """Signs of all leading principal minors by fraction-free elimination."""
    previous = 1
    count = 0
    while len(matrix):
        pivot = matrix[0, 0]
        assert type(pivot) is int and pivot != 0
        count += int(previous*pivot < 0)
        reduced = pivot*matrix[1:, 1:] - np.outer(matrix[1:, 0], matrix[0, 1:])
        assert all(x % previous == 0 for x in reduced.flat)
        matrix = reduced // previous
        previous = pivot
    return count


def inertia(b, denominator):
    assert all(not e.y for e in b.flat)
    a = np.array([[int(e.x)*2**80 // denominator for e in row] for row in b],
                 dtype=object)
    assert (a == a.T).all()
    error = np.eye(12, dtype=object)*2**24
    lo, hi = negatives(a-error), negatives(a+error)
    assert lo == hi
    return lo


def certify(coeffs, pivot, seed):
    terms = list(minor_terms(pivot))
    z, k = numerics(terms, seed, coeffs)
    assert all(2*(x.x*x.x+x.y*x.y) < 3*Z*Z for x in z)
    den = lcm(*(c.denominator for c in coeffs))
    weights = np.array([int(c*den) for c in coeffs], dtype=object)
    assert all(abs(w) <= 5*den and w == c*den for w, c in zip(weights, coeffs))
    m, n, g, f, jac, b = evaluate(terms, z, ZZ_I(Z, 0), weights)
    scale = den * Z**9
    assert row_norm(k) < P*2**48
    assert 4*row_norm(np.eye(12, dtype=object)*(P*scale) - k@jac) < P*scale
    assert max(map(size, f))*2**180 < scale
    assert size(n)*2**40 > den*Z**3 and size(g)*2**40 > Z**6
    assert m[triples.index(pivot)] == ZZ_I(Z**3, 0)
    if any(x.y for x in z):
        assert max(abs(x.y) for x in z)*2**40 > Z
        return m, None
    assert not n.y and not g.y and g.x >= Z**6
    idx = inertia(b, den**2 * Z**12)
    return m, (idx, Fraction(n.x**2, g.x*den**2))


def distinct(a, b):
    i = next(i for i, x in enumerate(a) if x == ZZ_I(Z**3, 0))
    assert any(size(a[i]*y-b[i]*x)*2**40 > Z**6 for x, y in zip(a, b))


def seeds(name):
    for line in (data / f"{name}.txt").read_text().splitlines():
        a = list(map(int, line.split()))
        assert len(a) == 27 and tuple(a[:3]) in triples
        yield tuple(a[:3]), list(zip(a[3:15], a[15:], strict=True))


def positive(name, tensor, coeffs):
    """Verify integer frame directly by its 35 transformed coordinates."""
    assert all((tensor == -tensor.swapaxes(i, j)).all() for i, j in [(0, 1), (1, 2)])
    rows = Path(__file__).with_name("frames.txt").read_text().splitlines()
    j = rows.index(name)+1
    frame = Matrix([list(map(int, line.split())) for line in rows[j:j+7]])
    assert frame.shape == (7, 7) and frame.det() > 0
    plus = {(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 3, 6), (1, 4, 6)}
    minus = {(0, 5, 6), (2, 4, 5)}
    for i in triples:
        a = sum(c*int(frame.extract(i, t).det())
                for c, t in zip(coeffs, triples, strict=True) if c)
        assert (a > 0) - (a < 0) == int(i in plus) - int(i in minus)


# Positive heights from Proposition 5.2, in millionths, grouped by index.
TABLE = {
    "inverted": {
        4: [381767], 6: [782260], 7: [881214, 988980, 1060000],
        8: [997866, 999297, 1060160, 1060934], 9: [1000000, 1063733],
        10: [1735909], 12: [4772839],
    },
    "ordered": {
        4: [799000], 6: [903511], 7: [914121, 949848, 950016],
        8: [914134, 943255, 950068, 952159], 9: [960080, 960080],
        10: [1087003], 12: [1136003],
    },
}


def check_table(name, points):
    """Compare squared enclosures with the printed half-unit boundaries."""
    entries = [(i, r) for i, row in TABLE[name].items() for r in row]
    err = Fraction(1, 2**76)
    for (idx, u), (i, r) in zip(sorted(points), sorted(entries), strict=True):
        assert idx == i and r > 0
        assert Fraction(2*r-1, 2*10**6)**2 < u-err
        assert u+err < Fraction(2*r+1, 2*10**6)**2
    print(name, "verified all", len(entries), "six-place heights")


def check(name):
    tensor = law(name)
    coeffs = [Fraction(tensor[t]) for t in triples]
    positive(name, tensor, coeffs)
    planes, points = [], []
    for pivot, seed in seeds(name):
        m, point = certify(coeffs, pivot, seed)
        for other in planes:
            distinct(m, other)
        planes.append(m)
        if point is not None:
            if name == "ordered" and point[0] == 9:
                # The rotation negates m246/m146 in one-based indices.
                # A nonzero ratio rules out a fixed plane.
                assert pivot == (0, 3, 5)
                assert m[triples.index((0, 3, 5))] == ZZ_I(Z**3, 0)
                a = m[triples.index((1, 3, 5))]
                assert not a.y and 10*abs(a.x) > 7*Z**3
            points.append(point)
    assert len(planes) == 21 and len(points) == 13
    profile = tuple(sum(i == j for i, _ in points) for j in range(4, 13))
    assert profile == (1, 0, 1, 3, 4, 2, 1, 0, 1)
    check_table(name, points)
    inversions = 0
    for i, u in points:
        for j, v in points:
            if i <= 7 and j >= 9:
                assert abs(u-v)*2**35 > 1
                if u > v:
                    assert (i, j) == (7, 9)
                    inversions += 1
    print(name, len(planes), "simple roots, profile", profile, "inversions", inversions)
    print("Approximations by index", [(i, round(float(x)**.5, 8)) for i, x in sorted(points)])
    return inversions


def negative_eigenvalues(h):
    """Descartes is exact for the nonzero real roots of a symmetric matrix."""
    h = Matrix(h)
    assert h == h.T and h.det() != 0
    c = [x for x in (-h).charpoly().all_coeffs() if x != 0]
    return sum(int(bool(x*y < 0)) for x, y in zip(c, c[1:]))


def witness():
    """Rational check of W and V, independent of the root isolation."""
    w = law("inverted")
    c, s, k, _ = pair_data()
    identity = np.eye(7, dtype=object)
    p, r, n = identity[:3], identity[3:6], identity[6]
    q = [c[i]*p[i] + s[i]*r[i] for i in range(3)]
    normal = [-s[i]*p[i] + c[i]*r[i] for i in range(3)]

    def omega(a, b, d):
        return a @ (w @ d) @ b

    for frame, rest, height, index in ((p, [*r, n], 1, 9),
                                       (q, [*normal, n], k, 7)):
        basis = np.array([*frame, *rest], dtype=object)
        assert (basis @ basis.T == identity).all()
        assert omega(*frame) == height
        slots = list(product(range(3), range(4)))
        h = np.zeros((12, 12), dtype=object)
        for a, (i, j) in enumerate(slots):
            v = list(frame)
            v[i] = rest[j]
            assert omega(*v) == 0
            h[a, a] = -height
            for b, (l, t) in enumerate(slots):
                if i != l:
                    u = v.copy()
                    u[l] = rest[t]
                    h[a, b] = omega(*u)
        assert negative_eigenvalues(h) == index
        print("rational witness, height", height, "index", index)


def tie(values, expected):
    """Two simple critical planes with equal heights and the expected indices.

    The values belong to 123, 145, 246, 347, 167, 257, 356. The signs are
    those of the octonionic form, so the form is positive by Lemma 5.1.
    """
    a = [Fraction(0)]*35
    lines = dict(zip([(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 3, 6),
                      (0, 5, 6), (1, 4, 6), (2, 4, 5)], values))
    assert [x > 0 for x in values] == [True]*4 + [False, True, False]
    for t, x in lines.items():
        a[triples.index(t)] = Fraction(x)
    w = tensor_of(a)
    found = []
    for p in [(0, 1, 2), (0, 3, 4)]:
        rest = [i for i in range(7) if i not in p]
        slots = list(product(range(3), rest))
        h = np.array([[0]*12 for _ in slots], dtype=object)
        for m, (i, r) in enumerate(slots):
            v = list(p)
            v[i] = r
            assert w[tuple(v)] == 0
            h[m, m] = -w[p]
            for n, (l, s) in enumerate(slots):
                if i != l:
                    u = list(v)
                    u[l] = s
                    h[m, n] = w[tuple(u)]
        found.append((int(w[p]), negative_eigenvalues(h)))
    print("tie:", found)
    assert found == expected


def symmetry():
    """The second form is invariant under a rotation with entries 1 and -1."""
    sign = (-1, 1, -1, -1, 1, -1, 1)
    assert prod(sign) == 1
    assert all(x == 0 or prod(sign[i] for i in t) == 1 for t, x in zip(triples, MATE))


if __name__ == "__main__":
    tie([327, 327, 190, 199, -587, 438, -528], [(327, 7), (327, 8)])
    tie([902, 902, 843, 471, -708, 415, -974], [(902, 9), (902, 8)])
    symmetry()
    witness()
    assert check("inverted") == 1
    assert check("ordered") == 0
