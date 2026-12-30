"""P-DEGREE21 via an ordinary projective bundle tower. No torus weights."""
from itertools import combinations

if not __debug__:
    raise SystemExit("Enable assertions")


def linear(p, coeffs):
    """Multiply by sum_i coeffs[i] x_i modulo (x_1^7,x_2^7,x_3^7)."""
    out = {}
    for e, a in p.items():
        for i, b in enumerate(coeffs):
            if b and e[i] < 6:
                f = e[:i] + (e[i]+1,) + e[i+1:]
                out[f] = out.get(f, 0) + a*b
    return {e: a for e, a in out.items() if a}


def total(p, coeffs, inverse=False):
    """Multiply by 1 + linear form, or by its inverse."""
    q = p.copy()
    sign = -1 if inverse else 1
    while p:
        p = linear(p, coeffs)
        for e, a in p.items():
            q[e] = q.get(e, 0) + sign*a
        if not inverse:
            break
        sign *= -1
    return q


def term(i, j=None, sign=1):
    return tuple(int(t == i) + sign*int(t == j) for t in range(3))


def euler(r, remove_hyperplane):
    # Lift the integration on Fl(r,3;7) to Fl(1,2,3;7).
    # The internal full flags in S and W/S integrate this monomial to 1.
    power = tuple((r if i < r else 3)-1-i for i in range(3))
    p = {power: 1}
    for i, j in combinations(range(3), 2):
        p = linear(p, term(j, i, -1))  # x_j - x_i

    # Tangent of Fl(r,3;7) = W^* (7-W) + S^* (W/S) in K theory.
    for i in range(3):
        for _ in range(7):
            p = total(p, term(i))
        for j in range(3):
            if i != j and not (i < r <= j):
                p = total(p, term(i, j, -1), inverse=True)

    # Zero locus of Sym^2 W^* / Sym^2(W/S)^*: multiply by e(E)/c(E).
    for i in range(r):
        for j in range(i, 3):
            root = term(i, j)
            p = total(linear(p, root), root, inverse=True)
    if remove_hyperplane:
        p = total(p, (1, 1, 1), inverse=True)
    return p.get((6, 6, 6), 0)


def main():
    compact = [euler(r, False) for r in range(4)]
    complement = [euler(r, True) for r in range(4)]
    degree = sum((-1)**r * a for r, a in enumerate(complement))
    print("Euler of compact radical flags", compact)
    print("After deleting hyperplane", complement)
    print("Alternating sum", degree)
    assert compact == [35, 60, 36, 8]
    assert complement == [5, -12, 12, 8] and degree == 21


if __name__ == "__main__":
    main()
