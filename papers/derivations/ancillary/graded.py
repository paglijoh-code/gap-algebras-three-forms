#!/usr/bin/env python3
"""Graded Lie algebras, graded modules N, and cochains with values in N^*.

A cochain is a function of i elements of H and one element of N; its weight
is the sum of these i+1 weights.  All arithmetic is exact, over Q[parameters].
Ranks are bounded from below by elimination with rational pivots only, so a
bound holds for all values of the parameters.  Requires SymPy.
"""
from itertools import combinations
import sympy as sp


def clean(vec):
    vec = {k: sp.expand(t) for k, t in vec.items()}
    return {k: t for k, t in vec.items() if t != 0}


def add(x, y, t=1):
    out = dict(x)
    for k, u in y.items():
        out[k] = out.get(k, 0) + t * u
    return clean(out)


class Pair:
    """hw, nw: weights; br[(g,h)], act[(g,v)]: sparse images."""

    def __init__(self, hw, br, nw, act):
        self.hw, self.nw = dict(hw), dict(nw)
        self.br = {k: clean(v) for k, v in br.items()}
        self.act = {k: clean(v) for k, v in act.items()}
        self.pos = {h: i for i, h in enumerate(self.hw)}
        self.check()

    def bracket(self, g, h):
        if (g, h) in self.br:
            return self.br[(g, h)]
        return {k: -t for k, t in self.br.get((h, g), {}).items()}

    def on(self, h, vec):
        out = {}
        for v, t in vec.items():
            out = add(out, self.act.get((h, v), {}), t)
        return out

    def commutator(self, g, h, v):
        return add(self.on(g, self.on(h, {v: 1})), self.on(h, self.on(g, {v: 1})), -1)

    def check(self):
        for (g, h), im in self.br.items():
            assert all(self.hw[k] == self.hw[g] + self.hw[h] for k in im)
        for (g, v), im in self.act.items():
            assert all(self.nw[k] == self.hw[g] + self.nw[v] for k in im)
        for g, h in combinations(self.hw, 2):
            for v in self.nw:
                com = self.commutator(g, h, v)
                for k, t in self.bracket(g, h).items():
                    com = add(com, self.act.get((k, v), {}), -t)
                assert not com, ("not a module", g, h, v, com)
        for g, h, k in combinations(self.hw, 3):
            tot = {}
            for p, q, r in ((g, h, k), (h, k, g), (k, g, h)):
                for z, t in self.bracket(p, q).items():
                    tot = add(tot, self.bracket(z, r), t)
            assert not tot, ("Jacobi", g, h, k, tot)

    def cells(self, deg, w):
        return [(hs, v) for hs in combinations(self.hw, deg) for v in self.nw
                if sum(self.hw[h] for h in hs) + self.nw[v] == w]

    def dims(self, w):
        """Dimension of the piece of weight w of N."""
        return sum(1 for v in self.nw.values() if v == w)

    def top(self, deg):
        return max(self.nw.values()) + sum(sorted(self.hw.values())[-deg:])

    def diff(self, deg, w):
        """The differential C^deg -> C^(deg+1) in weight w, as sparse rows."""
        col = {k: j for j, k in enumerate(self.cells(deg, w))}
        rows = []
        for hs, v in self.cells(deg + 1, w):
            row = {}

            def put(args, u, t):
                if len(set(args)) < len(args):
                    return
                idx = [self.pos[h] for h in args]
                inv = sum(1 for p, q in combinations(idx, 2) if p > q)
                key = col[(tuple(sorted(args, key=self.pos.get)), u)]
                row[key] = row.get(key, 0) + (-1) ** inv * t

            for p, h in enumerate(hs):
                for u, t in self.act.get((h, v), {}).items():
                    put(hs[:p] + hs[p + 1:], u, -(-1) ** p * t)
            for p, q in combinations(range(len(hs)), 2):
                rest = tuple(h for k, h in enumerate(hs) if k not in (p, q))
                for z, t in self.bracket(hs[p], hs[q]).items():
                    put((z,) + rest, v, (-1) ** (p + q) * t)
            rows.append(clean(row))
        return rows


def rank(rows):
    """A lower bound for the rank, valid at every value of the parameters.
    The bound is the rank if there are no parameters."""
    rows = [dict(r) for r in rows if r]
    count = 0
    while True:
        best = None
        for i, r in enumerate(rows):
            for j, t in r.items():
                if t.is_Rational and (best is None or len(r) < best[0]):
                    best = (len(r), i, j)
        if best is None:
            return count
        _, i, j = best
        piv = rows.pop(i)
        count += 1
        new = []
        for r in rows:
            if j in r:
                r = add(r, piv, -r[j] / piv[j])
            if r:
                new.append(r)
        rows = new


def composition_zero(m, w):
    first, second = m.diff(1, w), m.diff(2, w)
    for r in second:
        tot = {}
        for j, t in r.items():
            tot = add(tot, first[j], t)
        assert not tot


def h2_zero(m, w):
    """H^2(H, N^*) = 0 in weight w at every value of the parameters."""
    composition_zero(m, w)
    size = len(m.cells(2, w))
    r1, r2 = rank(m.diff(1, w)), rank(m.diff(2, w))
    return r1 + r2 == size, (size, r1, r2)


def h1_bound(m, last, missing=0):
    """Right side of the count of H^1 through weight `last`; `missing` is the
    dimension of N in weight `last` when that piece is not part of m."""
    tot = -missing
    for w in range(1, last + 1):
        tot += len(m.cells(1, w)) - len(m.cells(2, w)) - m.dims(w) + rank(m.diff(2, w))
    return tot
