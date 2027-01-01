"""Exact calculation 6: three degree-98 determinants with no common factor."""
from itertools import combinations
from math import prod
from sympy import isprime
from sympy.polys.domains import GF
from sympy.polys.rings import ring

if not __debug__:
    raise RuntimeError("Enable assertions")

p = 65537
assert isprime(p)
R, t = ring("t", GF(p))
axes = tuple(range(1, 8))
lines = [l for l in combinations(axes, 3) if l[0] ^ l[1] == l[2]]
assert len(lines) == 7
off = (7, 911, 52, 613, 37, 19, 929)
step = (2, 13, 31, 43, 17, 71, 79)


def test(order):
    assert sorted(order) == list(range(7))
    d = [None] + [off[i] + step[i] * t for i in order]
    # The common numerator for column a, up to a row-dependent sign.
    col = {a: prod(d[i ^ a] - d[i] for i in axes if i < (i ^ a)) for a in axes}
    assert prod(col.values()).degree() == 21
    entry = {0: R.one}
    denominators = R.one
    for line in lines:
        q, sign = {}, {}
        for a in axes:
            if a in line:
                continue
            x, y, z = (d[i ^ a] - d[i] for i in line)
            sign[a] = (-1) ** sum(i > (i ^ a) for i in line)
            assert x*y*z == sign[a] * col[a]
            q[a] = x*y + x*z + y*z
        assert len(q) == 4
        denominators *= prod(q.values())
        row = {a: sign[a] * prod(q[i] for i in q if i != a) for a in q}
        new = {}
        for mask, val in entry.items():
            for a, item in row.items():
                if (mask >> a) & 1:
                    continue
                parity = (-1) ** ((mask >> a).bit_count())
                dest = mask | (1 << a)
                new[dest] = new.get(dest, R.zero) + parity * val * item
        entry = new
    determinant = entry[254]
    assert determinant.degree() == 42 and denominators.degree() == 56
    return determinant * denominators


if __name__ == "__main__":
    g = R.zero
    for order in (range(7), (3, 6, 1, 4, 0, 2, 5), (5, 2, 6, 1, 0, 4, 3),
                  (2, 4, 5, 0, 3, 6, 1), (1, 5, 3, 4, 2, 0, 6)):
        q = test(order)
        g = g.gcd(q)
        print(tuple(order), q.degree(), g.degree())
        if g.degree() == 0:
            break
    assert g.degree() == 0
