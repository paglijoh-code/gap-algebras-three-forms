#!/usr/bin/env python3
"""Exact checks for the structure constants in table.tex.

Python 3.8 or newer, standard library only. All arithmetic is in the
integers and the rationals. The input is table.tex, the same file that
is typeset as the table of the paper.
"""
import re
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

# ---------------------------------------------------------------- input
WEIGHTS = {'e': range(1, 8), 'f': (7, 8, 9, 10, 11, 13, 14)}
BASIS = [(s, w) for s in 'ef' for w in WEIGHTS[s]]
INDEX = {b: i for i, b in enumerate(BASIS)}
WT = [w for _, w in BASIS]
N = len(BASIS)
PARAMS = ['p_2', 'q_2', 'p_3', 'p_4', 'p_5']
PWT = [2, 2, 3, 4, 5]
ONE = (0, 0, 0, 0, 0)

# A polynomial is a dict {exponent vector: nonzero integer}.


def parse_poly(text):
    """Read a sum of integer monomials, for example -4p_2q_2+2q_2^2."""
    out = {}
    terms = re.findall(r'[+-]?[^+-]+', text)
    assert ''.join(terms) == text, text
    for term in terms:
        m = re.fullmatch(r'([+-]?)(\d*)((?:[pq]_\d(?:\^\d)?)*)', term)
        assert m and (m[2] or m[3]), term
        exps = [0] * 5
        for name, power in re.findall(r'([pq]_\d)(?:\^(\d))?', m[3]):
            exps[PARAMS.index(name)] += int(power or 1)
        c = int(m[2] or 1) * (-1 if m[1] == '-' else 1)
        assert tuple(exps) not in out, text
        out[tuple(exps)] = c
    return out


def read_table(path):
    """Return {(i, j): {k: polynomial}} for i < j."""
    table = {}
    vec = r'([ef])_\{(\d+)\}'
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r'\\br\{%s\}\{%s\}\{(.*)\}' % (vec, vec), line)
        assert m, line
        i, j = INDEX[m[1], int(m[2])], INDEX[m[3], int(m[4])]
        assert i < j and (i, j) not in table, line
        body, pos, row = m[5].replace(' ', ''), 0, {}
        pat = re.compile(r'([+-]?)(?:\(([^()]*)\)|([^()ef]*))' + vec)
        while pos < len(body):
            t = pat.match(body, pos)
            assert t, body
            poly = parse_poly(t[2] if t[2] is not None else (t[3] or '1'))
            if t[1] == '-':
                poly = {e: -c for e, c in poly.items()}
            k = INDEX[t[4], int(t[5])]
            assert k not in row, line
            row[k] = poly
            pos = t.end()
        table[i, j] = row
    return table


def specialize(table, values):
    """Substitute parameter values. Return full[i][j] = {k: number}."""
    full = [[{} for _ in range(N)] for _ in range(N)]
    for (i, j), row in table.items():
        for k, poly in row.items():
            c = 0
            for exps, a in poly.items():
                for v, e in zip(values, exps):
                    a = a * v ** e
                c += a
            if c:
                full[i][j][k] = c
                full[j][i][k] = -c
    return full


def part(table, exps):
    """Coefficient of one monomial, as a bilinear map."""
    full = [[{} for _ in range(N)] for _ in range(N)]
    for (i, j), row in table.items():
        for k, poly in row.items():
            if exps in poly:
                full[i][j][k] = poly[exps]
                full[j][i][k] = -poly[exps]
    return full


# ------------------------------------------------------- exact elimination
def rank(rows):
    """Rank over Q of sparse rows {column: number}."""
    pivots = {}
    for row in rows:
        row = {c: Fraction(a) for c, a in row.items() if a}
        while row:
            c = min(row)
            if c not in pivots:
                lead = row[c]
                pivots[c] = {d: a / lead for d, a in row.items()}
                break
            a = row[c]
            for d, b in pivots[c].items():
                new = row.get(d, 0) - a * b
                if new:
                    row[d] = new
                else:
                    row.pop(d, None)
    return len(pivots)


def coboundary(law, src, dst):
    """delta(D) for the elementary map D: src -> dst, with
    delta(D)(u,v) = D[u,v] - [Du,v] - [u,Dv]. Keys are (i, j, k), i < j."""
    out = {}

    def add(i, j, k, c):
        if i > j:
            i, j, c = j, i, -c
        if i != j:
            out[i, j, k] = out.get((i, j, k), 0) + c

    for i, j in combinations(range(N), 2):
        if src in law[i][j]:
            add(i, j, dst, law[i][j][src])
    for j in range(N):
        if j != src:
            for k, c in law[dst][j].items():
                add(src, j, k, -c)
    return {key: c for key, c in out.items() if c}


def derivation_dimension(law):
    """N^2 minus the rank of delta."""
    return N * N - rank(coboundary(law, s, d) for s in range(N) for d in range(N))


def is_derivation(law, D):
    """D is given as {(src, dst): number}."""
    total = {}
    for (s, d), c in D.items():
        for key, a in coboundary(law, s, d).items():
            total[key] = total.get(key, 0) + c * a
    return not any(total.values())


def adjoint(law, i):
    return {(j, k): c for j in range(N) for k, c in law[i][j].items()}


def displayed_law():
    """The algebra displayed in the introduction, typed from its displayed brackets."""
    full = [[{} for _ in range(N)] for _ in range(N)]

    def add(u, v, w, c):
        i, j, k = INDEX[u], INDEX[v], INDEX[w]
        full[i][j][k] = full[i][j].get(k, 0) + c
        full[j][i][k] = full[j][i].get(k, 0) - c

    for i in WEIGHTS['e']:
        for j in WEIGHTS['e']:
            if i < j and i + j <= 7:
                add(('e', i), ('e', j), ('e', i + j), j - i)
        for j in WEIGHTS['f']:
            if i + j <= 14 and i + j != 12:
                add(('e', i), ('f', j), ('f', i + j), i + j - 12)
    for i, j, k, c in (
            (2, 5, 7, -1), (3, 4, 7, 3), (2, 6, 8, 2), (3, 5, 8, -4),
            (2, 7, 9, -1), (3, 6, 9, -1), (4, 5, 9, 8), (3, 7, 10, 2),
            (4, 6, 10, -4), (4, 7, 11, -1), (5, 6, 11, 3),
            (2, 3, 9, -1), (2, 4, 10, 1), (2, 5, 11, -1), (3, 4, 11, 2)):
        add(('e', i), ('e', j), ('f', k), c)
    return full


# ----------------------------------------------------------------- checks
def check(name, ok):
    print(('ok    ' if ok else 'FAIL  ') + name)
    if not ok:
        sys.exit(1)


def jacobi_holds(table):
    full = [[{} for _ in range(N)] for _ in range(N)]
    for (i, j), row in table.items():
        for k, poly in row.items():
            full[i][j][k] = poly
            full[j][i][k] = {e: -c for e, c in poly.items()}
    for i, j, k in combinations(range(N), 3):
        total = {}
        for a, b, c in ((i, j, k), (j, k, i), (k, i, j)):
            for m, p in full[a][b].items():
                for n, q in full[m][c].items():
                    for e1, c1 in p.items():
                        for e2, c2 in q.items():
                            key = n, tuple(map(sum, zip(e1, e2)))
                            total[key] = total.get(key, 0) + c1 * c2
        if any(total.values()):
            return False
    return True


def main():
    table = read_table(Path(__file__).resolve().parent / 'table.tex')
    check('table read: %d brackets' % len(table), len(table) == 45)

    check('(a) every coefficient of [u,v] at w is homogeneous of weight '
          'wt(w)-wt(u)-wt(v)',
          all(sum(map(int.__mul__, e, PWT)) == WT[k] - WT[i] - WT[j]
              for (i, j), row in table.items()
              for k, poly in row.items() for e in poly))
    check('(b) Jacobi identity, as polynomials in the five parameters',
          jacobi_holds(table))

    B = part(table, ONE)
    d = derivation_dimension(B)
    check('(c) dim Der(B) = %d' % d, d == 16)
    U = {(INDEX['e', 1], INDEX['f', 13]): 1}
    T = {(INDEX['e', 2], INDEX['f', 14]): 1}
    E = {(i, i): WT[i] for i in range(N)}
    maps = [adjoint(B, i) for i in range(N) if BASIS[i] != ('f', 14)] + [U, T, E]
    check('    13 adjoint maps, U, T and E are independent derivations of B',
          len(maps) == 16 and rank(maps) == 16
          and all(is_derivation(B, D) for D in maps))

    for r in (2, 3, 4, 5):
        columns = [coboundary(B, s, d) for s in range(N) for d in range(N)
                   if WT[d] - WT[s] == r]
        linear = []
        for n in range(5):
            if PWT[n] == r:
                law = part(table, tuple(int(m == n) for m in range(5)))
                linear.append({(i, j, k): c for i, j in combinations(range(N), 2)
                               for k, c in law[i][j].items()})
        r0, r1 = rank(columns), rank(columns + linear)
        check('(d) weight %d: rank of delta_B is %d, and %d with the linear '
              'parameter terms' % (r, r0, r1), r1 == r0 + len(linear))

    law = displayed_law()
    check('(e) the brackets displayed in the paper are the table at '
          '(0,0,0,1,0)', law == specialize(table, (0, 0, 0, 1, 0)))
    d = derivation_dimension(law)
    check('    direct count for this algebra: dim Der = %d' % d,
          d == 15)

    print('All checks passed.')


if __name__ == '__main__':
    main()
