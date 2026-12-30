# Lean proofs of the graded chain theorem and the action theorem

`Chain` is a complete proof of both theorems in the introduction of [the chain paper](../papers/chain/main.pdf). `Action` is a complete proof of the main theorem, the corollary and the finite-support lemma of [the actions paper](../papers/actions/main.pdf). They have no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`, as recorded in `Chain/Axioms.lean` and `Action/Axioms.lean`. They need Lean v4.36.0 and Mathlib v4.36.0.

Here `K` is a field of characteristic zero and `q ≥ 2`. A *gap algebra* (`IsGap`) is a graded Lie algebra with a basis vector in each degree `1, q, q+1, …` and `[e_1, e_i] = e_{i+1}`.

## The chain theorem

| Theorem | Module | Content |
|---|---|---|
| `isModel` | `Main` | A row `b` with `A(i,j) = Δ^i b_j` antisymmetric and satisfying Jacobi is zero, constant or Witt from index 1 on |
| `IsGap.classification` | `Algebra` | Every gap algebra has, after rescaling, the commuting, shift or Witt table |
| `IsRow.isChain`, `IsChain.exists_algebra` | `Algebra` | Each of the three tables occurs |
| `table_unique` | `Algebra` | No two of them are isomorphic by a degree-preserving isomorphism |

## The action theorem

| Theorem | Module | Content |
|---|---|---|
| `classification` | `Main` | Theorem 1.1. For each of the three algebras, the sequences `x` for which `e_1 v_n = v_{n+1}`, `e_q v_n = x_n v_{n+q}` defines a module are exactly those listed |
| `coincidences` | `Main` | The only coincidences among the `X(a, λ)` are `X(a, 0) = X(a+1, 1)` |
| `all_rows` | `Main` | Corollary 1.2, for any row `b` with `b 0 = 0` and a nonconstant `x` |
| `finite_support_nat`, `finite_support_int` | `Rows` | Lemma 4.1, on ℕ and on ℤ |
| `isAction_iff` | `Module` | Lemma 2.1 on ℕ: modules are the solutions of the equations (R) |
| `commuting_iff`, `shift_iff`, `witt_iff` | `Rows`, `Main` | The three lists in terms of (R), both directions |

The paper's `X_n(a, λ)` is `X q (n + a) λ`. The lists are `CommutingForm`, `ShiftForm` and
`WittForm`. The proof for Witt differs from the paper: it has no interpolation determinants and no
spaces of functions. Not formalized: Lemma 2.1 on ℤ, the comparison with tensor density modules
and the remarks on earlier work.

The planes paper is not formalized.

## Building

```sh
lake exe cache get
lake build
```

Each module was checked separately, in import order, with warnings treated as errors.
