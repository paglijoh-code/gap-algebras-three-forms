#!/usr/bin/env python3
"""The transverse case: all graded modules, and the counts that exclude them."""
import sympy as sp
from graded import Pair, h1_bound, h2_zero

a, b = sp.symbols("a b")
F = sp.Rational


def algebra(s, k, a):
    """y, x, v_0..v_{s-1} in weights 1, k, k+1+i."""
    hw = {"y": 1, "x": k}
    hw.update({f"v{i}": k + 1 + i for i in range(s)})
    br = {("x", "y"): {"v0": 1}}
    for i in range(s - 1):
        br[("y", f"v{i}")] = {f"v{i+1}": 1}
    if k == 2:
        for i in range(s - 2):
            br[("x", f"v{i}")] = {f"v{i+2}": a}
    return hw, br


def complete(s, k, a, nw, act):
    """Add the action of v_0 = [x,y] and v_{i+1} = [y,v_i]."""
    from graded import add
    hw, br = algebra(s, k, a)
    act = dict(act)

    def on(h, vec):
        out = {}
        for v, t in vec.items():
            out = add(out, act.get((h, v), {}), t)
        return out
    prev = ("x", "y")
    for i in range(s + 1):
        g, h = prev
        new = {v: add(on(g, on(h, {v: 1})), on(h, on(g, {v: 1})), -1) for v in nw}
        if i == s:
            assert not any(new.values()), "v_s acts nontrivially"
            break
        for v, im in new.items():
            act[(f"v{i}", v)] = im
        prev = ("y", f"v{i}")
    return Pair(hw, br, nw, act)


def high(m, start, label):
    for w in range(start, m.top(2) + 1):
        ok, data = h2_zero(m, w)
        assert ok, (label, w, data)
    print(f"  {label}: H^2 = 0 in weights {start}..{m.top(2)}")


def leading(s):
    """x^2 d = v_0 d; basis x^j d, 0 <= j <= s+1."""
    nw = {j: j for j in range(s + 2)}
    act = {}
    for j in range(s + 1):
        act[("x", j)] = {j + 1: 1}
        act[("y", j)] = {j + 1: -j}
    m = complete(s, 1, 0, nw, act)
    assert m.act[("v0", 0)] == {2: 1} and not m.act[("y", 0)]
    return m


def second(s, last, a, b):
    """The modules with x^2 d = kappa t_1.  `last` names the last vector."""
    kap = -a - 2 * b
    nw = {"d": 0, "e": 2, "t0": 3, "t1": 4}
    act = {("x", "d"): {"e": 1}, ("y", "e"): {"t0": -1}, ("x", "e"): {"t1": kap},
           ("y", "t0"): {"t1": 1}}
    if s >= 3:
        nw["t2"] = 5
        act[("y", "t1")] = {"t2": 1}
        act[("x", "t0")] = {"t2": a + b}
    nw["S"] = 6
    act[("x", "t1")] = {"S": 1}
    if s >= 4:
        nw["t3"] = 6
        act[("y", "t2")] = {"t3": 1}
        act[("x", "t1")]["t3"] = a + b
    if last in ("T", "R"):
        nw["T"] = 7
        act[("x", "t2")] = {"T": 3}
        act[("y", "S")] = {"T": 2}
    if last == "R":
        nw["R"] = 8
        act[("y", "T")] = {"R": 1}
        act[("x", "S")] = {"R": -3 * (2 * a + b)}
    if last == "U":
        nw["U"] = 8
        act[("x", "t3")] = {"U": 1}
        act[("x", "S")] = {"U": 2 * a + b}
    return complete(s, 2, a, nw, act)


def low_piece(s, top):
    """The quotient of N by the weights above `top`, for the counts of H^1.
    Only weights and the actions on d and e enter the ranks that are used."""
    m = second(min(s, 4), "S", a, b) if s >= 3 else second(2, "S", 0, b)
    nw = {v: w for v, w in m.nw.items() if w <= top}
    act = {(h, v): {u: t for u, t in im.items() if u in nw}
           for (h, v), im in m.act.items() if v in nw and h in "xy"}
    return complete(s, 2, a if s >= 3 else 0, nw, act)


def main():
    for s in range(2, 6):
        m = leading(s)
        top = s + 1
        high(m, top + min(s + 2, 5), f"x^2 d = v_0 d, s={s}")

    # Necessary dimensions: count through weight l when weight l of N is missing.
    for s in range(2, 11):
        assert h1_bound(low_piece(s, 3), 4) >= 3
        if s >= 3:
            assert h1_bound(low_piece(s, 4), 5) >= 3
        assert h1_bound(low_piece(s, 5), 6) >= (4 if s >= 4 else 3)
    print("  low counts through weights 4, 5, 6: done for s = 2..10")
    assert h1_bound(low_piece(5, 6), 7) >= 3
    assert h1_bound(low_piece(4, 6), 8) >= 3
    print("  s=5 through weight 7, s=4 and dim N=7 through weight 8: at least 3")

    line = F(5, 2) * b
    high(second(2, "S", sp.Integer(0), b), 11, "s=2")
    high(second(3, "S", a, b), 12, "s=3, last weight 6")
    high(second(3, "T", line, b), 13, "s=3, last weight 7")
    high(second(3, "R", line, b), 14, "s=3, last weight 8")
    high(second(4, "T", line, b), 14, "s=4, last weight 7")
    high(second(4, "U", a, b), 15, "s=4, last weight 8")
    print("transverse.py: all checks passed")


if __name__ == "__main__":
    main()
