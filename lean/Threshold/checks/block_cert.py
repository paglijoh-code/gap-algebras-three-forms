"""Writes the size 9 certificate in Block.lean, with exact rational arithmetic.

Prints the Lean text between the two `certificate` markers of that file; with `--write` it
replaces it in place. Unknowns are x i a, minus x 0 0 on the diagonal. Each is shown to vanish
by a combination of equations and earlier results, taking the smallest combination first."""
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

NINE = {(5,7,8):(-1,1,0),(1,2,3):(1,-1,0),(2,5,6):(0,1,-1),(3,6,7):(-1,0,1),(0,2,8):(1,0,-1),
        (0,5,7):(1,-1,0),(4,6,7):(-1,1,0),(0,3,6):(0,1,-1),(1,4,8):(-2,1,1),(3,4,5):(1,-1,0),
        (2,4,5):(1,0,-1)}

B = {}  # B[a, j, k]
for (i, j, k), (x, y, z) in NINE.items():
    for a, p, q, c in ((i, j, k, x), (j, k, i, y), (k, i, j, z)):
        if c:
            B[a, p, q] = B.get((a, p, q), 0) + c
            B[a, q, p] = B.get((a, q, p), 0) - c


def column(j, k):
    return [(a, B[a, j, k]) for a in range(9) if B.get((a, j, k))]


def add(d, k, v):
    d[k] = d.get(k, 0) + v
    if not d[k]:
        del d[k]


EQ = {}
for i, j, k in combinations(range(9), 3):
    e = {}
    for p, q, r in ((i, j, k), (j, k, i), (k, i, j)):
        for a, c in column(q, r):
            add(e, (p, a), Fraction(c))
    EQ[i, j, k] = e

TARGETS = [(i, a) for i in range(9) for a in range(9) if (i, a) != (0, 0)]


def solve():
    """List of (target, {equation: coefficient}) in order of proof."""
    known, out = set(), []
    while len(known) < len(TARGETS):
        # Echelon form of the equations with known unknowns removed, remembering combinations.
        piv, found = {}, {}
        order = sorted(EQ, key=lambda t: sum(u not in known and u != (0, 0) for u in EQ[t]))
        for t in order:
            r = {u: v for u, v in EQ[t].items() if u not in known and u != (0, 0)}
            comb = {t: Fraction(1)}
            for p, (pr, pc) in piv.items():
                if p in r:
                    f = r[p]
                    for u, v in pr.items(): add(r, u, -f * v)
                    for u, v in pc.items(): add(comb, u, -f * v)
            if not r:
                continue
            p = min(r)
            f = r[p]
            r = {u: v / f for u, v in r.items()}
            comb = {u: v / f for u, v in comb.items()}
            for q, (qr, qc) in piv.items():
                if p in qr:
                    g = qr[p]
                    for u, v in r.items(): add(qr, u, -g * v)
                    for u, v in comb.items(): add(qc, u, -g * v)
            piv[p] = (r, comb)
            new = [(len(c), q, c) for q, (qr, c) in piv.items() if len(qr) == 1]
            if new and min(new)[0] <= 2:
                break
        size, q, c = min((len(c), q, c) for q, (qr, c) in piv.items() if len(qr) == 1)
        known.add(q)
        out.append((q, dict(c)))
    return out


def num(c):
    return f"({c})" if c < 0 or c.denominator != 1 else f"{c}"


def lin(terms):
    """`terms` is a list of (coefficient, name)."""
    s = ""
    for c, n in terms:
        sign = "-" if c < 0 else "+"
        body = n if abs(c) == 1 else f"{abs(c)} * {n}"
        s += f" {sign} {body}" if s else ("-" if c < 0 else "") + body
    return s or "0"


def wrap(line, indent="    "):
    out, cur = [], line[:len(line) - len(line.lstrip())]
    for w in line.split():
        if cur.strip() and len(cur) + len(w) + 1 > 98:
            out.append(cur)
            cur = indent + w
        else:
            cur = f"{cur} {w}" if cur.strip() else cur + w
    return out + [cur]


def name(u):
    i, a = u
    return f"d{i}" if i == a else f"z{i}{a}"


def emit():
    sol = solve()
    used = sorted({t for _, c in sol for t in c})
    pairs = sorted({p for i, j, k in used for p in ((j, k), (k, i), (i, j))})
    L = []
    for j, k in pairs:
        col = column(j, k)
        l = ", ".join(f"({a}, {c})" for a, c in col)
        rhs = lin([(c, f"v {a}") for a, c in col])
        L += wrap(f"private theorem s{j}{k} (v : Fin 9 → ℚ) : ∑ a, v a * b9 a {j} {k} = {rhs} := by")
        if col:
            L += wrap(f"  refine (sum_sparse v (fun a ↦ z9 a {j} {k}) [{l}] (by decide)).trans ?_")
            L += ["  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]",
                  "  push_cast", "  ring", ""]
        else:
            L += wrap(f"  exact (sum_sparse v (fun a ↦ z9 a {j} {k}) [] (by decide)).trans rfl")
            L += [""]
    L += ["private theorem ker9 (x : Fin 9 → Fin 9 → ℚ) (h : ∀ i j k, phi b9 x i j k = 0) :",
          "    ∃ c : ℚ, ∀ i a, x i a = if i = a then c else 0 := by"]
    for i, j, k in used:
        terms = []
        for p, q, r in ((i, j, k), (j, k, i), (k, i, j)):
            terms += [(c, f"x {p} {a}") for a, c in column(q, r)]
        L += wrap(f"  have e{i}{j}{k} : {lin(terms)} = 0 := by")
        L += [f"    have := h {i} {j} {k}",
              f"    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s{j}{k}, s{k}{i}, "
              f"s{i}{j}] at this",
              "    linear_combination this"]
    done = set()
    for u, comb in sol:
        rest = {}
        for t, c in comb.items():
            for v, w in EQ[t].items():
                add(rest, v, c * w)
        assert rest.pop(u) == 1
        rest.pop((0, 0), None)
        assert set(rest) <= done, rest
        terms = [(c, "e%d%d%d" % t) for t, c in sorted(comb.items())]
        terms += [(-c, name(v)) for v, c in sorted(rest.items())]
        goal = f"x {u[0]} {u[1]} = " + ("x 0 0" if u[0] == u[1] else "0")
        L += wrap(f"  have {name(u)} : {goal} := by")
        L += wrap(f"    linear_combination {lin(terms)}", "      ")
        done.add(u)
    L += ["  have off : ∀ i a : Fin 9, i ≠ a → x i a = 0 := by",
          "    intro i a hia", "    fin_cases i <;> fin_cases a"]
    L += wrap("    exacts [" + ", ".join("absurd rfl hia" if i == a else f"z{i}{a}"
                                         for i in range(9) for a in range(9)) + "]", "      ")
    L += ["  have dia : ∀ i : Fin 9, x i i = x 0 0 := by", "    intro i", "    fin_cases i"]
    L += wrap("    exacts [rfl, " + ", ".join(f"d{i}" for i in range(1, 9)) + "]", "      ")
    L += ["  refine ⟨x 0 0, fun i a ↦ ?_⟩", "  split_ifs with hia", "  · subst hia",
          "    exact dia i", "  · exact off i a hia"]
    return "\n".join(L) + "\n"


BEGIN, END = "/-! #### certificate -/\n\n", "\n/-! #### end of certificate -/\n"
if __name__ == "__main__":
    text = emit()
    if "--write" in sys.argv:
        path = Path(__file__).resolve().parents[1] / "Block.lean"
        src = path.read_text()
        head, rest = src.split(BEGIN)
        path.write_text(head + BEGIN + text + END + rest.split(END)[1])
        print(text.count("\n"), "lines")
    else:
        print(text)
