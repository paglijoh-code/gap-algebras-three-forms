# Lean proofs of the graded chain theorem, the action theorem and the height comparison

`Chain` is a complete proof of both theorems in the introduction of [the chain paper](../papers/chain/main.pdf). `Action` is a complete proof of the main theorem, the corollary and the finite-support lemma of [the actions paper](../papers/actions/main.pdf). `Planes` proves one theorem of [the planes paper](../papers/planes/main.pdf), Theorem 1.2. They have no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`, as recorded in `Chain/Axioms.lean`, `Action/Axioms.lean` and `Planes/Axioms.lean`. They need Lean v4.36.0 and Mathlib v4.36.0.

In `Chain` and `Action`, `K` is a field of characteristic zero and `q ≥ 2`. A *gap algebra* (`IsGap`) is a graded Lie algebra with a basis vector in each degree `1, q, q+1, …` and `[e_1, e_i] = e_{i+1}`.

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


## Heights of critical planes (`Planes`)

This is Theorem 1.2 of [the planes paper](../papers/planes/main.pdf), for a three-form `ω` on `ℝ⁷`.
An oriented plane is an orthonormal frame `p : Fin 3 → ℝ⁷`.

| Theorem | Module | Content |
|---|---|---|
| `notie` | `Main` | Theorem 1.2. For positive `ω`, a simple critical plane of index at most 7 and one of index at least 9 have different positive heights |
| `index_of_equal_height` | `Main` | For any `ω`: at equal positive height, both indices are at least 8 or both are at most 8 |
| `critical_iff` | `Hessian` | Critical planes are the planes closed under the product |
| `hessian` | `Hessian` | Lemma 2.2: the second derivative of the height is the quadratic form `hess` |
| `exists_ne_zero`, `height_ne_zero` | `Positive` | Lemma 2.1, first two statements |
| `hess_equivalent` | `Frames` | The Hessian does not depend on the frame |

`index` is Mathlib's `sigNeg` of `hess`, the largest dimension of a negative definite subspace.
Not formalized: Theorem 1.1 (the two examples), Corollary 1.3 and Theorem 1.4 (the 21 planes).

## Building

```sh
lake exe cache get
lake build
```

Each module was checked separately, in import order, with warnings treated as errors.
