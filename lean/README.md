# Lean proof of the graded chain theorem

This is a complete proof of both theorems in the introduction of [the paper](../papers/chain/main.pdf). It has no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, as recorded in `Chain/Axioms.lean`. It needs Lean v4.36.0 and Mathlib v4.36.0.

Here `K` is a field of characteristic zero and `q ≥ 2`. A *gap algebra* (`IsGap`) is a graded Lie algebra with a basis vector in each degree `1, q, q+1, …` and `[e_1, e_i] = e_{i+1}`.

| Theorem | Module | Content |
|---|---|---|
| `isModel` | `Main` | A row `b` with `A(i,j) = Δ^i b_j` antisymmetric and satisfying Jacobi is zero, constant or Witt from index 1 on |
| `IsGap.classification` | `Algebra` | Every gap algebra has, after rescaling, the commuting, shift or Witt table |
| `IsRow.isChain`, `IsChain.exists_algebra` | `Algebra` | Each of the three tables occurs |
| `table_unique` | `Algebra` | No two of them are isomorphic by a degree-preserving isomorphism |

The other two papers are not formalized.

## Building

```sh
lake exe cache get
lake build
```

Each module was checked separately, in import order, with warnings treated as errors.
