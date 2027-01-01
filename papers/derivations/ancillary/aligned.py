#!/usr/bin/env python3
"""The aligned case, and the filtered deformations of the two graded laws."""
import sys
from itertools import combinations
from pathlib import Path
import sympy as sp
from graded import Pair, add, clean, rank, composition_zero

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify  # noqa: E402  (reads table.tex)

R = sp.Rational


def module(k, u, a):
    """H = <x, y, v_0..v_{u-1}>, N = <d, e, t_0..t_{k-1}>."""
    hw = {"x": 1, "y": 2}
    hw.update({f"v{i}": i + 3 for i in range(u)})
    nw = {"d": 0, "e": 1}
    nw.update({f"t{i}": i + 3 for i in range(k)})
    br = {("x", "y"): {"v0": 1}}
    for i in range(u):
        if i + 1 < u:
            br[("x", f"v{i}")] = {f"v{i+1}": 1}
        if i + 2 < u:
            br[("y", f"v{i}")] = {f"v{i+2}": a}
    act = {("x", "d"): {"e": 1}, ("y", "e"): {"t0": -1}}
    for i in range(k):
        if i + 1 < k:
            act[("x", f"t{i}")] = {f"t{i+1}": R(i + 1, i + 2)}
        if i + 2 < k:
            act[("y", f"t{i}")] = {f"t{i+2}": a}

    def on(h, vec):
        out = {}
        for v, t in vec.items():
            out = add(out, act.get((h, v), {}), t)
        return out
    prev = ("x", "y")
    for i in range(u):
        g, h = prev
        new = {v: add(on(g, on(h, {v: 1})), on(h, on(g, {v: 1})), -1) for v in nw}
        for v, im in new.items():
            act[(f"v{i}", v)] = im
        assert new["d"] == ({f"t{i}": 1} if i < k else {})
        prev = ("x", f"v{i}")
    return Pair(hw, br, nw, act)            # checks all module relations


def h2(m, w):
    composition_zero(m, w)
    return len(m.cells(2, w)) - rank(m.diff(1, w)) - rank(m.diff(2, w))


def nullspace(rows, ncols):
    M = sp.zeros(len(rows), ncols)
    for i, r in enumerate(rows):
        for j, t in r.items():
            M[i, j] = t
    return M.nullspace()


def extension(a):
    """The graded law with k = u = 5 and a nonzero class of weight 14.
    Basis: H, then the dual basis of N, where n* has weight 14 - wt(n)."""
    m = module(5, 5, a)
    cells = m.cells(2, 14)
    first = m.diff(1, 14)
    base = rank(first)
    cols = [clean({i: r[j] for i, r in enumerate(first) if j in r})
            for j in range(len(m.cells(1, 14)))]
    for vec in nullspace(m.diff(2, 14), len(cells)):
        om = clean(dict(enumerate(vec)))
        if rank(cols + [om]) > base:
            break
    else:
        raise AssertionError("no class")
    wt = dict(m.hw)
    wt.update({v + "*": 14 - w for v, w in m.nw.items()})
    br = {k: dict(v) for k, v in m.br.items()}
    for (h, v), im in m.act.items():        # [h, u*] = -(u* o h)
        for u, t in im.items():
            key = (h, u + "*")
            br[key] = add(br.get(key, {}), {v + "*": -t})
    for i, t in om.items():
        (g, h), v = cells[i]
        br[(g, h)] = add(br.get((g, h), {}), {v + "*": t})
    return wt, br


def adjoint(wt, br):
    """Cochains with values in the algebra: N is the dual of the algebra, and
    a cochain of degree r has weight 14 - r."""
    nw = {v + "'": 14 - w for v, w in wt.items()}
    act = {}
    for (g, h), im in br.items():
        for k, t in im.items():             # h.k' = -(k' o ad h)
            act[(g, k + "'")] = add(act.get((g, k + "'"), {}), {h + "'": -t})
            act[(h, k + "'")] = add(act.get((h, k + "'"), {}), {g + "'": t})
    return Pair(wt, br, nw, act)            # checks the Jacobi identity


def table(g):
    der, second = {}, {}
    for r in range(1, 14):
        w = 14 - r
        composition_zero(g, w)
        r1, r2 = rank(g.diff(1, w)), rank(g.diff(2, w))
        der[r] = len(g.cells(1, w)) - r1
        second[r] = len(g.cells(2, w)) - r1 - r2
    return der, second


def span_dim(vecs):
    return rank(vecs)


def main():
    cases = [(1, u) for u in range(1, 4)] + [(2, u) for u in range(2, 7)]
    cases += [(3, u) for u in range(3, 8)] + [(4, 4), (4, 5), (4, 6), (5, 5)]
    for k, u in cases:
        for a in (sp.Integer(0), sp.Integer(1)):
            m = module(k, u, a)
            dims = {w: h2(m, w) for w in range(k + 9, m.top(2) + 1)}
            want = {14: 1} if k == 5 else {}
            assert {w: t for w, t in dims.items() if t} == want, (k, u, a, dims)
    print("  aligned: H^2 in weights >= k+9 is zero for the", len(cases) - 1,
          "pairs with k<5;\n  for k=u=5 it is one line, in weight 14")

    wt, br = extension(sp.Integer(0))
    g = adjoint(wt, br)
    der, second = table(g)
    print("  a=0: derivations by degree", list(der.values()))
    print("  a=0: H^2(g,g) by degree   ", list(second.values()))
    assert sum(der.values()) == 16
    assert all(second[r] == 0 for r in range(7, 14))
    for r in range(1, 6):                   # spanned by one nonzero adjoint map
        v = [x for x, w in wt.items() if w == r]
        assert der[r] == 1 and len(v) == 1
        assert any(v[0] in key for key, im in br.items() if clean(im))

    law = verify.specialize(verify.read_table(Path(verify.__file__).with_name("table.tex")),
                            [0] * 5)
    name = [f"{s}{w}" for s, w in verify.BASIS]
    wt = dict(zip(name, verify.WT))
    br = {(name[i], name[j]): {name[k]: sp.Integer(c) for k, c in law[i][j].items()}
          for i, j in combinations(range(14), 2) if law[i][j]}
    der, second = table(adjoint(wt, br))
    print("  B:   derivations by degree", list(der.values()))
    print("  B:   H^2(B,B) by degree   ", list(second.values()))
    assert sum(der.values()) == 15
    assert list(second.values()) == [0, 2, 1, 1, 1] + [0] * 8

    K = name[2:]
    M = [im for (g, h), im in br.items() if g in K and h in K]
    assert span_dim(M) == 7
    gens = [{"e7": sp.Integer(1), "f7": sp.Integer(3)}] + [
        {f"f{i}": sp.Integer(1)} for i in (8, 9, 10, 11, 13, 14)]
    assert span_dim(M + gens) == 7
    print("  B:   [K,K] is spanned by e7+3f7, f8, f9, f10, f11, f13, f14")
    print("aligned.py: all checks passed")


if __name__ == "__main__":
    main()
