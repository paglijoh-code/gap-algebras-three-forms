import Threshold.Statement
import Threshold.Indep
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! The block lemma for every size `9 (k + 1)`. Size 9 is an explicit certificate, written by
`checks/block_cert.py`. Larger sizes come from the direct sum of two good blocks, joined by one
small link term. -/

open MvPolynomial

namespace Threshold

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coefficient of `e_i ∧ e_j ∧ e_k` in `∑ X e_a ∧ b_a`. -/
private def phi (b : ι → ι → ι → ℚ) (x : ι → ι → ℚ) (i j k : ι) : ℚ :=
  ∑ a, (x i a * b a j k + x j a * b a k i + x k a * b a i j)

/-! ### Size 9 -/

/-- The terms `(i, j, k) : (x, y, z)` of the certificate. -/
private def terms9 : List ((Fin 9 × Fin 9 × Fin 9) × (ℤ × ℤ × ℤ)) :=
  [((5, 7, 8), (-1, 1, 0)), ((1, 2, 3), (1, -1, 0)), ((2, 5, 6), (0, 1, -1)),
    ((3, 6, 7), (-1, 0, 1)), ((0, 2, 8), (1, 0, -1)), ((0, 5, 7), (1, -1, 0)),
    ((4, 6, 7), (-1, 1, 0)), ((0, 3, 6), (0, 1, -1)), ((1, 4, 8), (-2, 1, 1)),
    ((3, 4, 5), (1, -1, 0)), ((2, 4, 5), (1, 0, -1))]

/-- `e_u ∧ e_v` as an alternating matrix. -/
private def wedge9 (u v j k : Fin 9) : ℤ :=
  (if j = u ∧ k = v then 1 else 0) - (if j = v ∧ k = u then 1 else 0)

private def z9 (a j k : Fin 9) : ℤ :=
  (terms9.map fun ((p, q, r), (x, y, z)) ↦
    (if a = p then x * wedge9 q r j k else 0) + (if a = q then y * wedge9 r p j k else 0) +
      (if a = r then z * wedge9 p q j k else 0)).sum

private def b9 (a j k : Fin 9) : ℚ := z9 a j k

private theorem sum_sparse (v : Fin 9 → ℚ) (z : Fin 9 → ℤ) (l : List (Fin 9 × ℤ))
    (h : ∀ a, z a = (l.map fun p ↦ if a = p.1 then p.2 else 0).sum) :
    ∑ a, v a * (z a : ℚ) = (l.map fun p ↦ v p.1 * (p.2 : ℚ)).sum := by
  obtain rfl : z = fun a ↦ (l.map fun p ↦ if a = p.1 then p.2 else 0).sum := funext h
  clear h
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add, Finset.sum_add_distrib, ih]
    simp

/-! #### certificate -/

private theorem s01 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 1 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 0 1) [] (by decide)).trans rfl

private theorem s02 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 2 = -v 8 := by
  refine (sum_sparse v (fun a ↦ z9 a 0 2) [(8, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s03 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 3 = -v 6 := by
  refine (sum_sparse v (fun a ↦ z9 a 0 3) [(6, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s04 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 4 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 0 4) [] (by decide)).trans rfl

private theorem s05 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 5 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 0 5) [] (by decide)).trans rfl

private theorem s06 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 6 = -v 3 := by
  refine (sum_sparse v (fun a ↦ z9 a 0 6) [(3, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s07 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 0 7 = v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 0 7) [(5, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s12 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 2 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 1 2) [] (by decide)).trans rfl

private theorem s13 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 3 = v 2 := by
  refine (sum_sparse v (fun a ↦ z9 a 1 3) [(2, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s14 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 4 = v 8 := by
  refine (sum_sparse v (fun a ↦ z9 a 1 4) [(8, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s15 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 5 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 1 5) [] (by decide)).trans rfl

private theorem s16 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 6 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 1 6) [] (by decide)).trans rfl

private theorem s17 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 7 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 1 7) [] (by decide)).trans rfl

private theorem s18 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 1 8 = -v 4 := by
  refine (sum_sparse v (fun a ↦ z9 a 1 8) [(4, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s20 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 0 = v 8 := by
  refine (sum_sparse v (fun a ↦ z9 a 2 0) [(8, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s23 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 3 = v 1 := by
  refine (sum_sparse v (fun a ↦ z9 a 2 3) [(1, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s24 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 4 = -v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 2 4) [(5, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s25 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 5 = -v 6 := by
  refine (sum_sparse v (fun a ↦ z9 a 2 5) [(6, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s26 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 6 = -v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 2 6) [(5, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s27 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 7 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 2 7) [] (by decide)).trans rfl

private theorem s28 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 2 8 = v 0 := by
  refine (sum_sparse v (fun a ↦ z9 a 2 8) [(0, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s30 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 0 = v 6 := by
  refine (sum_sparse v (fun a ↦ z9 a 3 0) [(6, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s31 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 1 = -v 2 := by
  refine (sum_sparse v (fun a ↦ z9 a 3 1) [(2, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s34 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 4 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 3 4) [] (by decide)).trans rfl

private theorem s35 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 5 = v 4 := by
  refine (sum_sparse v (fun a ↦ z9 a 3 5) [(4, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s36 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 6 = v 7 := by
  refine (sum_sparse v (fun a ↦ z9 a 3 6) [(7, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s37 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 7 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 3 7) [] (by decide)).trans rfl

private theorem s38 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 3 8 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 3 8) [] (by decide)).trans rfl

private theorem s40 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 0 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 4 0) [] (by decide)).trans rfl

private theorem s41 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 1 = -v 8 := by
  refine (sum_sparse v (fun a ↦ z9 a 4 1) [(8, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s42 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 2 = v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 4 2) [(5, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s45 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 5 = v 2 + v 3 := by
  refine (sum_sparse v (fun a ↦ z9 a 4 5) [(2, 1), (3, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s46 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 6 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 4 6) [] (by decide)).trans rfl

private theorem s47 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 7 = -v 6 := by
  refine (sum_sparse v (fun a ↦ z9 a 4 7) [(6, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s48 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 4 8 = -2 * v 1 := by
  refine (sum_sparse v (fun a ↦ z9 a 4 8) [(1, -2)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s50 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 0 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 5 0) [] (by decide)).trans rfl

private theorem s51 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 1 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 5 1) [] (by decide)).trans rfl

private theorem s52 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 2 = v 6 := by
  refine (sum_sparse v (fun a ↦ z9 a 5 2) [(6, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s53 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 3 = -v 4 := by
  refine (sum_sparse v (fun a ↦ z9 a 5 3) [(4, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s56 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 6 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 5 6) [] (by decide)).trans rfl

private theorem s57 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 7 = v 0 := by
  refine (sum_sparse v (fun a ↦ z9 a 5 7) [(0, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s58 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 5 8 = -v 7 := by
  refine (sum_sparse v (fun a ↦ z9 a 5 8) [(7, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s60 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 0 = v 3 := by
  refine (sum_sparse v (fun a ↦ z9 a 6 0) [(3, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s61 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 1 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 6 1) [] (by decide)).trans rfl

private theorem s62 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 2 = v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 6 2) [(5, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s63 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 3 = -v 7 := by
  refine (sum_sparse v (fun a ↦ z9 a 6 3) [(7, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s64 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 4 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 6 4) [] (by decide)).trans rfl

private theorem s67 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 7 = -v 3 - v 4 := by
  refine (sum_sparse v (fun a ↦ z9 a 6 7) [(3, -1), (4, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s68 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 6 8 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 6 8) [] (by decide)).trans rfl

private theorem s70 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 0 = -v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 7 0) [(5, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s71 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 1 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 7 1) [] (by decide)).trans rfl

private theorem s72 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 2 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 7 2) [] (by decide)).trans rfl

private theorem s73 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 3 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 7 3) [] (by decide)).trans rfl

private theorem s74 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 4 = v 6 := by
  refine (sum_sparse v (fun a ↦ z9 a 7 4) [(6, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s75 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 5 = -v 0 := by
  refine (sum_sparse v (fun a ↦ z9 a 7 5) [(0, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s78 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 7 8 = -v 5 := by
  refine (sum_sparse v (fun a ↦ z9 a 7 8) [(5, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s80 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 0 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 8 0) [] (by decide)).trans rfl

private theorem s81 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 1 = v 4 := by
  refine (sum_sparse v (fun a ↦ z9 a 8 1) [(4, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s82 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 2 = -v 0 := by
  refine (sum_sparse v (fun a ↦ z9 a 8 2) [(0, -1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s83 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 3 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 8 3) [] (by decide)).trans rfl

private theorem s84 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 4 = 2 * v 1 := by
  refine (sum_sparse v (fun a ↦ z9 a 8 4) [(1, 2)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s85 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 5 = v 7 := by
  refine (sum_sparse v (fun a ↦ z9 a 8 5) [(7, 1)] (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

private theorem s86 (v : Fin 9 → ℚ) : ∑ a, v a * b9 a 8 6 = 0 := by
  exact (sum_sparse v (fun a ↦ z9 a 8 6) [] (by decide)).trans rfl

private theorem ker9 (x : Fin 9 → Fin 9 → ℚ) (h : ∀ i j k, phi b9 x i j k = 0) :
    ∃ c : ℚ, ∀ i a, x i a = if i = a then c else 0 := by
  have e012 : x 1 8 = 0 := by
    have := h 0 1 2
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s12, s20, s01] at this
    linear_combination this
  have e013 : x 0 2 + x 1 6 = 0 := by
    have := h 0 1 3
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s13, s30, s01] at this
    linear_combination this
  have e014 : x 0 8 = 0 := by
    have := h 0 1 4
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s14, s40, s01] at this
    linear_combination this
  have e016 : x 1 3 = 0 := by
    have := h 0 1 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s16, s60, s01] at this
    linear_combination this
  have e017 : -x 1 5 = 0 := by
    have := h 0 1 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s17, s70, s01] at this
    linear_combination this
  have e018 : -x 0 4 = 0 := by
    have := h 0 1 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s18, s80, s01] at this
    linear_combination this
  have e023 : x 0 1 + x 2 6 - x 3 8 = 0 := by
    have := h 0 2 3
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s23, s30, s02] at this
    linear_combination this
  have e024 : -x 0 5 - x 4 8 = 0 := by
    have := h 0 2 4
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s24, s40, s02] at this
    linear_combination this
  have e025 : -x 0 6 - x 5 8 = 0 := by
    have := h 0 2 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s25, s50, s02] at this
    linear_combination this
  have e026 : -x 0 5 + x 2 3 - x 6 8 = 0 := by
    have := h 0 2 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s26, s60, s02] at this
    linear_combination this
  have e027 : -x 2 5 - x 7 8 = 0 := by
    have := h 0 2 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s27, s70, s02] at this
    linear_combination this
  have e028 : x 0 0 - x 8 8 = 0 := by
    have := h 0 2 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s28, s80, s02] at this
    linear_combination this
  have e034 : -x 4 6 = 0 := by
    have := h 0 3 4
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s34, s40, s03] at this
    linear_combination this
  have e035 : x 0 4 - x 5 6 = 0 := by
    have := h 0 3 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s35, s50, s03] at this
    linear_combination this
  have e036 : x 0 7 + x 3 3 - x 6 6 = 0 := by
    have := h 0 3 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s36, s60, s03] at this
    linear_combination this
  have e037 : -x 3 5 - x 7 6 = 0 := by
    have := h 0 3 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s37, s70, s03] at this
    linear_combination this
  have e038 : -x 8 6 = 0 := by
    have := h 0 3 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s38, s80, s03] at this
    linear_combination this
  have e045 : x 0 2 + x 0 3 = 0 := by
    have := h 0 4 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s45, s50, s04] at this
    linear_combination this
  have e046 : x 4 3 = 0 := by
    have := h 0 4 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s46, s60, s04] at this
    linear_combination this
  have e047 : -x 0 6 - x 4 5 = 0 := by
    have := h 0 4 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s47, s70, s04] at this
    linear_combination this
  have e048 : -2 * x 0 1 = 0 := by
    have := h 0 4 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s48, s80, s04] at this
    linear_combination this
  have e056 : x 5 3 = 0 := by
    have := h 0 5 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s56, s60, s05] at this
    linear_combination this
  have e057 : x 0 0 - x 5 5 = 0 := by
    have := h 0 5 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s57, s70, s05] at this
    linear_combination this
  have e058 : -x 0 7 = 0 := by
    have := h 0 5 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s58, s80, s05] at this
    linear_combination this
  have e067 : -x 0 3 - x 0 4 - x 6 5 - x 7 3 = 0 := by
    have := h 0 6 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s67, s70, s06] at this
    linear_combination this
  have e068 : -x 8 3 = 0 := by
    have := h 0 6 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s68, s80, s06] at this
    linear_combination this
  have e078 : -x 0 5 + x 8 5 = 0 := by
    have := h 0 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s80, s07] at this
    linear_combination this
  have e123 : x 1 1 - x 2 2 = 0 := by
    have := h 1 2 3
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s23, s31, s12] at this
    linear_combination this
  have e124 : -x 1 5 - x 2 8 = 0 := by
    have := h 1 2 4
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s24, s41, s12] at this
    linear_combination this
  have e125 : -x 1 6 = 0 := by
    have := h 1 2 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s25, s51, s12] at this
    linear_combination this
  have e128 : x 1 0 + x 2 4 = 0 := by
    have := h 1 2 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s28, s81, s12] at this
    linear_combination this
  have e134 : -x 3 8 + x 4 2 = 0 := by
    have := h 1 3 4
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s34, s41, s13] at this
    linear_combination this
  have e135 : x 1 4 + x 5 2 = 0 := by
    have := h 1 3 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s35, s51, s13] at this
    linear_combination this
  have e136 : x 1 7 + x 6 2 = 0 := by
    have := h 1 3 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s36, s61, s13] at this
    linear_combination this
  have e137 : x 7 2 = 0 := by
    have := h 1 3 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s37, s71, s13] at this
    linear_combination this
  have e138 : x 3 4 + x 8 2 = 0 := by
    have := h 1 3 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s38, s81, s13] at this
    linear_combination this
  have e145 : x 1 2 + x 1 3 + x 5 8 = 0 := by
    have := h 1 4 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s45, s51, s14] at this
    linear_combination this
  have e146 : x 6 8 = 0 := by
    have := h 1 4 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s46, s61, s14] at this
    linear_combination this
  have e147 : -x 1 6 + x 7 8 = 0 := by
    have := h 1 4 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s47, s71, s14] at this
    linear_combination this
  have e148 : -2 * x 1 1 + x 4 4 + x 8 8 = 0 := by
    have := h 1 4 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s48, s81, s14] at this
    linear_combination this
  have e157 : x 1 0 = 0 := by
    have := h 1 5 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s57, s71, s15] at this
    linear_combination this
  have e158 : -x 1 7 + x 5 4 = 0 := by
    have := h 1 5 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s58, s81, s15] at this
    linear_combination this
  have e167 : -x 1 3 - x 1 4 = 0 := by
    have := h 1 6 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s67, s71, s16] at this
    linear_combination this
  have e168 : x 6 4 = 0 := by
    have := h 1 6 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s68, s81, s16] at this
    linear_combination this
  have e178 : -x 1 5 + x 7 4 = 0 := by
    have := h 1 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s81, s17] at this
    linear_combination this
  have e234 : x 3 5 + x 4 1 = 0 := by
    have := h 2 3 4
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s34, s42, s23] at this
    linear_combination this
  have e235 : x 2 4 + x 3 6 + x 5 1 = 0 := by
    have := h 2 3 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s35, s52, s23] at this
    linear_combination this
  have e236 : x 2 7 + x 3 5 + x 6 1 = 0 := by
    have := h 2 3 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s36, s62, s23] at this
    linear_combination this
  have e237 : x 7 1 = 0 := by
    have := h 2 3 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s37, s72, s23] at this
    linear_combination this
  have e238 : -x 3 0 + x 8 1 = 0 := by
    have := h 2 3 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s38, s82, s23] at this
    linear_combination this
  have e245 : x 2 2 + x 2 3 + x 4 6 - x 5 5 = 0 := by
    have := h 2 4 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s45, s52, s24] at this
    linear_combination this
  have e246 : x 4 5 - x 6 5 = 0 := by
    have := h 2 4 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s46, s62, s24] at this
    linear_combination this
  have e247 : -x 2 6 - x 7 5 = 0 := by
    have := h 2 4 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s47, s72, s24] at this
    linear_combination this
  have e248 : -2 * x 2 1 - x 4 0 - x 8 5 = 0 := by
    have := h 2 4 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s48, s82, s24] at this
    linear_combination this
  have e256 : x 5 5 - x 6 6 = 0 := by
    have := h 2 5 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s56, s62, s25] at this
    linear_combination this
  have e257 : x 2 0 - x 7 6 = 0 := by
    have := h 2 5 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s57, s72, s25] at this
    linear_combination this
  have e258 : -x 2 7 - x 5 0 - x 8 6 = 0 := by
    have := h 2 5 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s58, s82, s25] at this
    linear_combination this
  have e267 : -x 2 3 - x 2 4 - x 7 5 = 0 := by
    have := h 2 6 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s67, s72, s26] at this
    linear_combination this
  have e268 : -x 6 0 - x 8 5 = 0 := by
    have := h 2 6 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s68, s82, s26] at this
    linear_combination this
  have e278 : -x 2 5 - x 7 0 = 0 := by
    have := h 2 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s82, s27] at this
    linear_combination this
  have e345 : x 3 2 + x 3 3 - x 4 4 = 0 := by
    have := h 3 4 5
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s45, s53, s34] at this
    linear_combination this
  have e346 : -x 4 7 = 0 := by
    have := h 3 4 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s46, s63, s34] at this
    linear_combination this
  have e347 : -x 3 6 = 0 := by
    have := h 3 4 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s47, s73, s34] at this
    linear_combination this
  have e348 : -2 * x 3 1 = 0 := by
    have := h 3 4 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s48, s83, s34] at this
    linear_combination this
  have e356 : -x 5 7 + x 6 4 = 0 := by
    have := h 3 5 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s56, s63, s35] at this
    linear_combination this
  have e357 : x 3 0 + x 7 4 = 0 := by
    have := h 3 5 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s57, s73, s35] at this
    linear_combination this
  have e358 : -x 3 7 + x 8 4 = 0 := by
    have := h 3 5 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s58, s83, s35] at this
    linear_combination this
  have e367 : -x 3 3 - x 3 4 + x 7 7 = 0 := by
    have := h 3 6 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s67, s73, s36] at this
    linear_combination this
  have e368 : x 8 7 = 0 := by
    have := h 3 6 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s68, s83, s36] at this
    linear_combination this
  have e378 : -x 3 5 = 0 := by
    have := h 3 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s83, s37] at this
    linear_combination this
  have e456 : x 6 2 + x 6 3 = 0 := by
    have := h 4 5 6
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s56, s64, s45] at this
    linear_combination this
  have e457 : x 4 0 + x 5 6 + x 7 2 + x 7 3 = 0 := by
    have := h 4 5 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s57, s74, s45] at this
    linear_combination this
  have e458 : -x 4 7 + 2 * x 5 1 + x 8 2 + x 8 3 = 0 := by
    have := h 4 5 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s58, s84, s45] at this
    linear_combination this
  have e467 : -x 4 3 - x 4 4 + x 6 6 = 0 := by
    have := h 4 6 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s67, s74, s46] at this
    linear_combination this
  have e468 : 2 * x 6 1 = 0 := by
    have := h 4 6 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s68, s84, s46] at this
    linear_combination this
  have e478 : -x 4 5 + 2 * x 7 1 - x 8 6 = 0 := by
    have := h 4 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s84, s47] at this
    linear_combination this
  have e567 : -x 5 3 - x 5 4 - x 6 0 = 0 := by
    have := h 5 6 7
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s67, s75, s56] at this
    linear_combination this
  have e568 : x 6 7 = 0 := by
    have := h 5 6 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s68, s85, s56] at this
    linear_combination this
  have e578 : -x 5 5 + x 7 7 + x 8 0 = 0 := by
    have := h 5 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s85, s57] at this
    linear_combination this
  have e678 : -x 6 5 - x 8 3 - x 8 4 = 0 := by
    have := h 6 7 8
    rw [phi, Finset.sum_add_distrib, Finset.sum_add_distrib, s78, s86, s67] at this
    linear_combination this
  have z18 : x 1 8 = 0 := by
    linear_combination e012
  have z08 : x 0 8 = 0 := by
    linear_combination e014
  have z13 : x 1 3 = 0 := by
    linear_combination e016
  have z15 : x 1 5 = 0 := by
    linear_combination -e017
  have z04 : x 0 4 = 0 := by
    linear_combination -e018
  have d8 : x 8 8 = x 0 0 := by
    linear_combination -e028
  have z46 : x 4 6 = 0 := by
    linear_combination -e034
  have z56 : x 5 6 = 0 := by
    linear_combination -e035 + z04
  have z86 : x 8 6 = 0 := by
    linear_combination -e038
  have z43 : x 4 3 = 0 := by
    linear_combination e046
  have z01 : x 0 1 = 0 := by
    linear_combination -1/2 * e048
  have z53 : x 5 3 = 0 := by
    linear_combination e056
  have d5 : x 5 5 = x 0 0 := by
    linear_combination -e057
  have z07 : x 0 7 = 0 := by
    linear_combination -e058
  have z83 : x 8 3 = 0 := by
    linear_combination -e068
  have z28 : x 2 8 = 0 := by
    linear_combination -e124 - z15
  have z16 : x 1 6 = 0 := by
    linear_combination -e125
  have z02 : x 0 2 = 0 := by
    linear_combination e013 - z16
  have z03 : x 0 3 = 0 := by
    linear_combination e045 - z02
  have z72 : x 7 2 = 0 := by
    linear_combination e137
  have z68 : x 6 8 = 0 := by
    linear_combination e146
  have z78 : x 7 8 = 0 := by
    linear_combination e147 + z16
  have z25 : x 2 5 = 0 := by
    linear_combination -e027 - z78
  have z10 : x 1 0 = 0 := by
    linear_combination e157
  have z24 : x 2 4 = 0 := by
    linear_combination e128 - z10
  have z14 : x 1 4 = 0 := by
    linear_combination -e167 - z13
  have z52 : x 5 2 = 0 := by
    linear_combination e135 - z14
  have z64 : x 6 4 = 0 := by
    linear_combination e168
  have z74 : x 7 4 = 0 := by
    linear_combination e178 + z15
  have z71 : x 7 1 = 0 := by
    linear_combination e237
  have d6 : x 6 6 = x 0 0 := by
    linear_combination -e256 + d5
  have d3 : x 3 3 = x 0 0 := by
    linear_combination e036 - z07 + d6
  have z70 : x 7 0 = 0 := by
    linear_combination -e278 - z25
  have z47 : x 4 7 = 0 := by
    linear_combination -e346
  have z36 : x 3 6 = 0 := by
    linear_combination -e347
  have z51 : x 5 1 = 0 := by
    linear_combination e235 - z24 - z36
  have z31 : x 3 1 = 0 := by
    linear_combination -1/2 * e348
  have z57 : x 5 7 = 0 := by
    linear_combination -e356 + z64
  have z30 : x 3 0 = 0 := by
    linear_combination e357 - z74
  have z81 : x 8 1 = 0 := by
    linear_combination e238 + z30
  have z87 : x 8 7 = 0 := by
    linear_combination e368
  have z35 : x 3 5 = 0 := by
    linear_combination -e378
  have z76 : x 7 6 = 0 := by
    linear_combination -e037 - z35
  have z41 : x 4 1 = 0 := by
    linear_combination e234 - z35
  have z20 : x 2 0 = 0 := by
    linear_combination e257 + z76
  have z82 : x 8 2 = 0 := by
    linear_combination e458 + z47 - 2 * z51 - z83
  have z34 : x 3 4 = 0 := by
    linear_combination e138 - z82
  have d7 : x 7 7 = x 0 0 := by
    linear_combination e367 + d3 + z34
  have d4 : x 4 4 = x 0 0 := by
    linear_combination -e467 - z43 + d6
  have d1 : x 1 1 = x 0 0 := by
    linear_combination -1/2 * e148 + 1/2 * d4 + 1/2 * d8
  have d2 : x 2 2 = x 0 0 := by
    linear_combination -e123 + d1
  have z23 : x 2 3 = 0 := by
    linear_combination e245 - d2 - z46 + d5
  have z05 : x 0 5 = 0 := by
    linear_combination -e026 + z23 - z68
  have z48 : x 4 8 = 0 := by
    linear_combination -e024 - z05
  have z85 : x 8 5 = 0 := by
    linear_combination e078 + z05
  have z75 : x 7 5 = 0 := by
    linear_combination -e267 - z23 - z24
  have z26 : x 2 6 = 0 := by
    linear_combination -e247 - z75
  have z38 : x 3 8 = 0 := by
    linear_combination -e023 + z01 + z26
  have z42 : x 4 2 = 0 := by
    linear_combination e134 + z38
  have z60 : x 6 0 = 0 := by
    linear_combination -e268 - z85
  have z32 : x 3 2 = 0 := by
    linear_combination e345 - d3 + d4
  have z61 : x 6 1 = 0 := by
    linear_combination 1/2 * e468
  have z27 : x 2 7 = 0 := by
    linear_combination e236 - z35 - z61
  have z50 : x 5 0 = 0 := by
    linear_combination -e258 - z27 - z86
  have z45 : x 4 5 = 0 := by
    linear_combination -e478 + 2 * z71 - z86
  have z06 : x 0 6 = 0 := by
    linear_combination -e047 - z45
  have z58 : x 5 8 = 0 := by
    linear_combination -e025 - z06
  have z12 : x 1 2 = 0 := by
    linear_combination e145 - z13 - z58
  have z65 : x 6 5 = 0 := by
    linear_combination -e246 + z45
  have z73 : x 7 3 = 0 := by
    linear_combination -e067 - z03 - z04 - z65
  have z40 : x 4 0 = 0 := by
    linear_combination e457 - z56 - z72 - z73
  have z21 : x 2 1 = 0 := by
    linear_combination -1/2 * e248 - 1/2 * z40 - 1/2 * z85
  have z54 : x 5 4 = 0 := by
    linear_combination -e567 - z53 - z60
  have z17 : x 1 7 = 0 := by
    linear_combination -e158 + z54
  have z62 : x 6 2 = 0 := by
    linear_combination e136 - z17
  have z63 : x 6 3 = 0 := by
    linear_combination e456 - z62
  have z67 : x 6 7 = 0 := by
    linear_combination e568
  have z80 : x 8 0 = 0 := by
    linear_combination e578 + d5 - d7
  have z84 : x 8 4 = 0 := by
    linear_combination -e678 - z65 - z83
  have z37 : x 3 7 = 0 := by
    linear_combination -e358 + z84
  have off : ∀ i a : Fin 9, i ≠ a → x i a = 0 := by
    intro i a hia
    fin_cases i <;> fin_cases a
    exacts [absurd rfl hia, z01, z02, z03, z04, z05, z06, z07, z08, z10, absurd rfl hia, z12, z13,
      z14, z15, z16, z17, z18, z20, z21, absurd rfl hia, z23, z24, z25, z26, z27, z28, z30, z31,
      z32, absurd rfl hia, z34, z35, z36, z37, z38, z40, z41, z42, z43, absurd rfl hia, z45, z46,
      z47, z48, z50, z51, z52, z53, z54, absurd rfl hia, z56, z57, z58, z60, z61, z62, z63, z64,
      z65, absurd rfl hia, z67, z68, z70, z71, z72, z73, z74, z75, z76, absurd rfl hia, z78, z80,
      z81, z82, z83, z84, z85, z86, z87, absurd rfl hia]
  have dia : ∀ i : Fin 9, x i i = x 0 0 := by
    intro i
    fin_cases i
    exacts [rfl, d1, d2, d3, d4, d5, d6, d7, d8]
  refine ⟨x 0 0, fun i a ↦ ?_⟩
  split_ifs with hia
  · subst hia
    exact dia i
  · exact off i a hia

/-! #### end of certificate -/

/-! ### Perturbation -/

/-- If `L₀` is injective, then so is `L₀ + t L₁` for some rational `t ≠ 0`. -/
private theorem exists_ne_zero_injective {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (L₀ L₁ : (n → ℚ) →ₗ[ℚ] (m → ℚ)) (h : ∀ z, L₀ z = 0 → z = 0) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ z, L₀ z + t • L₁ z = 0 → z = 0 := by
  let M : m → n → MvPolynomial Unit ℚ := fun i j ↦
    C (L₀ (fun k ↦ if j = k then 1 else 0) i) + X () * C (L₁ (fun k ↦ if j = k then 1 else 0) i)
  have hM : ∀ (y : Unit → ℚ) (z : n → ℚ) i,
      ∑ j, eval y (M i j) * z j = L₀ z i + y () * L₁ z i := by
    intro y z i
    rw [LinearMap.pi_apply_eq_sum_univ L₀ z, LinearMap.pi_apply_eq_sum_univ L₁ z]
    simp only [M, map_add, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨δ, hδ, H⟩ := exists_unit_of_injective M 0 fun z hz ↦ h z <| by
    ext i
    have e := hz i
    rw [hM] at e
    simpa using e
  have ne : δ * X () ≠ 0 :=
    mul_ne_zero (fun e ↦ hδ (by rw [e, map_zero])) (X_ne_zero ())
  obtain ⟨y, hy⟩ : ∃ y : Unit → ℚ, eval y (δ * X ()) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ne (MvPolynomial.funext fun y ↦ by rw [hc y, map_zero])
  rw [map_mul, eval_X] at hy
  refine ⟨y (), right_ne_zero_of_mul hy, fun z hz ↦ ?_⟩
  refine H ℚ y z ?_ fun i ↦ ?_
  · rw [aeval_eq_eval]
    exact (left_ne_zero_of_mul hy).isUnit
  · rw [aeval_eq_eval, hM]
    exact congrFun hz i

/-! ### Joining two good blocks -/

omit [DecidableEq ι] in
private theorem phi_add (b b' : ι → ι → ι → ℚ) (x : ι → ι → ℚ) (i j k : ι) :
    phi (b + b') x i j k = phi b x i j k + phi b' x i j k := by
  simp only [phi, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq ι] in
private theorem phi_smul (b : ι → ι → ι → ℚ) (t : ℚ) (x : ι → ι → ℚ) (i j k : ι) :
    phi (t • b) x i j k = t * phi b x i j k := by
  simp only [phi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq ι] in
private theorem phi_add_right (b : ι → ι → ι → ℚ) (x x' : ι → ι → ℚ) (i j k : ι) :
    phi b (x + x') i j k = phi b x i j k + phi b x' i j k := by
  simp only [phi, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq ι] in
private theorem phi_smul_right (b : ι → ι → ι → ℚ) (t : ℚ) (x : ι → ι → ℚ) (i j k : ι) :
    phi b (t • x) i j k = t * phi b x i j k := by
  simp only [phi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The identity on the indices in `p`, and zero elsewhere. -/
private def one_on (p : ι → ℚ) (i a : ι) : ℚ := if i = a then p i else 0

private theorem phi_one_on (b : ι → ι → ι → ℚ) (p : ι → ℚ) (i j k : ι) :
    phi b (one_on p) i j k = p i * b i j k + p j * b j k i + p k * b k i j := by
  simp [phi, one_on, Finset.sum_add_distrib, ite_mul]

/-- The direct sum of two blocks. -/
private def dsum (b : ι → ι → ι → ℚ) (c : κ → κ → κ → ℚ) : ι ⊕ κ → ι ⊕ κ → ι ⊕ κ → ℚ
  | .inl a, .inl i, .inl j => b a i j
  | .inr a, .inr i, .inr j => c a i j
  | _, _, _ => 0

/-- The kernel of a direct sum of good blocks consists of the two scalars. -/
private theorem dsum_ker [Nontrivial ι] [Nontrivial κ] {b : ι → ι → ι → ℚ} {c : κ → κ → κ → ℚ}
    (hb : IsBlock b) (hc : IsBlock c) (x : ι ⊕ κ → ι ⊕ κ → ℚ)
    (h : ∀ i j k, phi (dsum b c) x i j k = 0) :
    ∃ s t : ℚ, x = one_on (Sum.elim (fun _ ↦ s) fun _ ↦ t) := by
  obtain ⟨s, hs⟩ := hb.ker (fun i a ↦ x (.inl i) (.inl a)) fun i j k ↦ by
    simpa [phi, dsum, Fintype.sum_sum_type] using h (.inl i) (.inl j) (.inl k)
  obtain ⟨t, ht⟩ := hc.ker (fun i a ↦ x (.inr i) (.inr a)) fun i j k ↦ by
    simpa [phi, dsum, Fintype.sum_sum_type] using h (.inr i) (.inr j) (.inr k)
  have lr : ∀ f, (fun a ↦ x (.inr f) (.inl a)) = 0 := fun f ↦
    hb.indep _ fun i j ↦ by
      simpa [phi, dsum, Fintype.sum_sum_type] using h (.inl i) (.inl j) (.inr f)
  have rl : ∀ f, (fun a ↦ x (.inl f) (.inr a)) = 0 := fun f ↦
    hc.indep _ fun i j ↦ by
      simpa [phi, dsum, Fintype.sum_sum_type] using h (.inr i) (.inr j) (.inl f)
  refine ⟨s, t, ?_⟩
  ext (i | i) (a | a)
  · simpa [one_on] using hs i a
  · simpa [one_on] using congrFun (rl i) a
  · simpa [one_on] using congrFun (lr i) a
  · simpa [one_on] using ht i a

private def delta (u p : ι) : ℚ := if p = u then 1 else 0

/-- `e_u ∧ e_v` as an alternating matrix. -/
private def wedge (u v p q : ι) : ℚ := delta u p * delta v q - delta v p * delta u q

/-- The term `(I, J, F) : (1, 0, -1)`. -/
private def link (I J F a p q : ι) : ℚ := delta I a * wedge J F p q - delta F a * wedge I J p q

/-- Some `e_i ∧ e_j` is not in the span of the `b a`, by counting dimensions. -/
private theorem exists_wedge_not_mem (b : ι → ι → ι → ℚ) (h : 9 ≤ Fintype.card ι) :
    ∃ u v : ι, ¬∃ y : ι → ℚ, ∀ p q, ∑ a, y a * b a p q = wedge u v p q := by
  by_contra hc
  push Not at hc
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  let e : Fin (m + 2) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  let pair : Fin (m + 1) ⊕ Fin m → Fin (m + 2) × Fin (m + 2) :=
    Sum.elim (fun j ↦ (0, j.succ)) fun j ↦ (1, j.succ.succ)
  let R : (ι → ℚ) →ₗ[ℚ] (Fin (m + 1) ⊕ Fin m → ℚ) :=
    { toFun := fun y s ↦ ∑ a, y a * b a (e (pair s).1) (e (pair s).2)
      map_add' := fun y y' ↦ by
        ext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t y ↦ by
        ext s; simp [mul_assoc, Finset.mul_sum] }
  have lt : ∀ s, (pair s).1 < (pair s).2 := by
    rintro (j | j)
    · exact Fin.succ_pos j
    · exact Fin.succ_lt_succ_iff.mpr (Fin.succ_pos j)
  have inj : Function.Injective pair := by
    rintro (j | j) (k | k) hjk <;> simp [pair, Prod.ext_iff] at hjk <;> simp [hjk]
  have surj : LinearMap.range R = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [pi_eq_sum_univ z]
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨y, hy⟩ := hc (e (pair s).1) (e (pair s).2)
    refine ⟨y, funext fun s' ↦ (hy _ _).trans ?_⟩
    have no : ¬((pair s').1 = (pair s).2 ∧ (pair s').2 = (pair s).1) := fun ⟨h1, h2⟩ ↦
      lt_asymm (lt s) (h1 ▸ h2 ▸ lt s')
    have yes : (pair s').1 = (pair s).1 ∧ (pair s').2 = (pair s).2 ↔ s = s' := by
      rw [← Prod.ext_iff, inj.eq_iff, eq_comm]
    have split : ∀ (P : Prop) [Decidable P] (Q : Prop) [Decidable Q],
        ((if P then 1 else 0) * if Q then 1 else 0 : ℚ) = if P ∧ Q then 1 else 0 := by
      intro P _ Q _
      rw [ite_and, ite_mul, one_mul, zero_mul]
    simp only [wedge, delta, e.apply_eq_iff_eq, split, yes, ite_eq_right no, sub_zero]
  have := LinearMap.finrank_range_le R
  rw [surj, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at this
  omega

/-- The induction step: a good block of size at least 9 and the block of size 9 join. -/
private theorem join (b : ι → ι → ι → ℚ) (hb : IsBlock b) (card : 9 ≤ Fintype.card ι)
    (c : Fin 9 → Fin 9 → Fin 9 → ℚ) (hc : IsBlock c) :
    ∃ b' : ι ⊕ Fin 9 → ι ⊕ Fin 9 → ι ⊕ Fin 9 → ℚ, IsBlock b' := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_wedge_not_mem b card
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  let I : ι ⊕ Fin 9 := .inl u
  let J : ι ⊕ Fin 9 := .inl v
  let F : ι ⊕ Fin 9 := .inr 0
  let I₀ : ι ⊕ Fin 9 := .inl i₀
  let Φ := dsum b c
  let Ψ := link I J F
  let left : ι ⊕ Fin 9 → ℚ := Sum.elim (fun _ ↦ 1) fun _ ↦ 0
  have scalar : ∀ s i j k, phi Φ (one_on (Sum.elim (fun _ ↦ s) fun _ ↦ 0)) i j k = 0 := by
    intro s i j k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp [phi_one_on, Φ, dsum]
    linear_combination s * hb.one i j k
  have Φdiag : ∀ a i, Φ a i i = 0 := by
    rintro (a | a) (i | i) <;> simp [Φ, dsum, hb.diag, hc.diag]
  have Φalt : ∀ a i j, Φ a i j = -Φ a j i := by
    rintro (a | a) (i | i) (j | j) <;> simp [Φ, dsum] <;> first | exact hb.alt .. | exact hc.alt ..
  have Φone : ∀ i j k, Φ i j k + Φ j k i + Φ k i j = 0 := by
    rintro (i | i) (j | j) (k | k) <;> simp [Φ, dsum] <;> first | exact hb.one .. | exact hc.one ..
  have Ψdiag : ∀ a i, Ψ a i i = 0 := fun a i ↦ by simp only [Ψ, link, wedge]; ring
  have Ψalt : ∀ a i j, Ψ a i j = -Ψ a j i := fun a i j ↦ by simp only [Ψ, link, wedge]; ring
  have Ψone : ∀ i j k, Ψ i j k + Ψ j k i + Ψ k i j = 0 := fun i j k ↦ by
    simp only [Ψ, link, wedge]; ring
  have Ψleft : ∀ p q : ι, phi Ψ (one_on left) (.inl p) (.inl q) F = wedge u v p q := by
    intro p q
    have ll : ∀ a a' : ι, delta (.inl a : ι ⊕ Fin 9) (.inl a') = delta a a' := fun _ _ ↦ by
      simp [delta]
    have lr : ∀ (a : ι) (g : Fin 9), delta (.inl a : ι ⊕ Fin 9) (.inr g) = 0 := fun _ _ ↦ by
      simp [delta]
    have rl : ∀ (g : Fin 9) (a : ι), delta (.inr g : ι ⊕ Fin 9) (.inl a) = 0 := fun _ _ ↦ by
      simp [delta]
    have rr : delta F F = 1 := ite_eq_left rfl
    simp only [F] at rr
    simp [phi_one_on, left, Ψ, link, wedge, I, J, F, ll, lr, rl, rr]
    ring
  let X' : ((ι ⊕ Fin 9) × (ι ⊕ Fin 9) ⊕ Unit → ℚ) →ₗ[ℚ] (ι ⊕ Fin 9 → ι ⊕ Fin 9 → ℚ) :=
    { toFun := fun z i a ↦ z (.inl (i, a))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L₀ : ((ι ⊕ Fin 9) × (ι ⊕ Fin 9) ⊕ Unit → ℚ) →ₗ[ℚ]
      ((ι ⊕ Fin 9) × (ι ⊕ Fin 9) × (ι ⊕ Fin 9) ⊕ Bool → ℚ) :=
    { toFun := fun z ↦ Sum.elim
        (fun q ↦ phi Φ (X' z) q.1 q.2.1 q.2.2 + z (.inr ()) * phi Ψ (one_on left) q.1 q.2.1 q.2.2)
        fun e ↦ bif e then X' z I₀ I₀ else X' z F F
      map_add' := fun z z' ↦ by
        ext (q | (_ | _))
        · simp only [map_add, Sum.elim_inl, Pi.add_apply, phi_add_right]
          ring
        · rfl
        · rfl
      map_smul' := fun t z ↦ by
        ext (q | (_ | _))
        · simp only [map_smul, Sum.elim_inl, Pi.smul_apply, phi_smul_right, smul_eq_mul,
            RingHom.id_apply]
          ring
        · rfl
        · rfl }
  let L₁ : ((ι ⊕ Fin 9) × (ι ⊕ Fin 9) ⊕ Unit → ℚ) →ₗ[ℚ]
      ((ι ⊕ Fin 9) × (ι ⊕ Fin 9) × (ι ⊕ Fin 9) ⊕ Bool → ℚ) :=
    { toFun := fun z ↦ Sum.elim (fun q ↦ phi Ψ (X' z) q.1 q.2.1 q.2.2) 0
      map_add' := fun z z' ↦ by
        ext (q | e)
        · simp only [map_add, Sum.elim_inl, Pi.add_apply, phi_add_right]
        · simp
      map_smul' := fun t z ↦ by
        ext (q | e)
        · simp only [map_smul, Sum.elim_inl, Pi.smul_apply, phi_smul_right, smul_eq_mul,
            RingHom.id_apply]
        · simp }
  have inj : ∀ z, L₀ z = 0 → z = 0 := by
    intro z hz
    have eqs : ∀ i j k, phi Φ (X' z) i j k + z (.inr ()) * phi Ψ (one_on left) i j k = 0 :=
      fun i j k ↦ congrFun hz (.inl (i, j, k))
    have s0 : z (.inr ()) = 0 := by
      by_contra s0
      refine huv ⟨fun a ↦ -(z (.inr ()))⁻¹ * X' z F (.inl a), fun p q ↦ ?_⟩
      have e : ∑ a, X' z F (.inl a) * b a p q + z (.inr ()) * wedge u v p q = 0 := by
        rw [← Ψleft]
        simpa [phi, Φ, dsum, F, Fintype.sum_sum_type] using eqs (.inl p) (.inl q) F
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [eq_neg_of_add_eq_zero_left e]
      field_simp
    obtain ⟨s, t, hx⟩ := dsum_ker hb hc (X' z) fun i j k ↦ by
      simpa [s0] using eqs i j k
    have hs : s = 0 := by
      have : X' z I₀ I₀ = 0 := congrFun hz (.inr true)
      simpa [hx, one_on, I₀] using this
    have ht : t = 0 := by
      have : X' z F F = 0 := congrFun hz (.inr false)
      simpa [hx, one_on, F] using this
    ext (⟨i, a⟩ | _)
    · change X' z i a = 0
      rw [hx, hs, ht]
      rcases i with i | i <;> simp [one_on]
    · exact s0
  obtain ⟨t, t0, ht⟩ := exists_ne_zero_injective L₀ L₁ inj
  refine ⟨Φ + t • Ψ, fun a i ↦ ?_, fun a i j ↦ ?_, fun i j k ↦ ?_, fun x hx ↦ ?_⟩
  · simp [Φdiag, Ψdiag]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Φalt a i j, Ψalt a i j]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination Φone i j k + t * Ψone i j k
  replace hx : ∀ i j k, phi (Φ + t • Ψ) x i j k = 0 := hx
  -- remove the total scalar, then split off the scalar on the left block
  let r : ℚ := x F F
  let s : ℚ := x I₀ I₀ - r
  let w : ι ⊕ Fin 9 → ι ⊕ Fin 9 → ℚ := t⁻¹ • (x - one_on (fun _ ↦ r) -
    one_on (Sum.elim (fun _ ↦ s) fun _ ↦ 0))
  have hw : x = t • w + one_on (Sum.elim (fun _ ↦ s) fun _ ↦ 0) + one_on (fun _ ↦ r) := by
    simp only [w, smul_inv_smul₀ t0]
    abel
  have sl : one_on (Sum.elim (fun _ : ι ↦ s) fun _ : Fin 9 ↦ 0) = s • one_on left := by
    ext (i | i) a <;> simp [one_on, left]
  have total : ∀ i j k, phi (Φ + t • Ψ) (one_on fun _ ↦ r) i j k = 0 := by
    intro i j k
    rw [phi_add, phi_smul, phi_one_on, phi_one_on]
    linear_combination r * Φone i j k + t * r * Ψone i j k
  have wI : w I₀ I₀ = 0 := by simp [w, one_on, s, I₀]
  have wF : w F F = 0 := by simp [w, one_on, r, F]
  clear_value w s r
  have main : L₀ (Sum.elim (fun q ↦ w q.1 q.2) fun _ ↦ s) +
      t • L₁ (Sum.elim (fun q ↦ w q.1 q.2) fun _ ↦ s) = 0 := by
    ext (⟨i, j, k⟩ | e)
    · change phi Φ w i j k + s * phi Ψ (one_on left) i j k + t * phi Ψ w i j k = 0
      have e := hx i j k
      have e0 := scalar s i j k
      rw [hw, phi_add_right, phi_add_right, total, phi_add, phi_add, phi_smul, phi_smul,
        phi_smul_right, phi_smul_right, e0, sl, phi_smul_right] at e
      refine (mul_eq_zero.mp (?_ : t * _ = 0)).resolve_left t0
      linear_combination e
    · cases e
      · change w F F + t * 0 = 0
        rw [wF, mul_zero, add_zero]
      · change w I₀ I₀ + t * 0 = 0
        rw [wI, mul_zero, add_zero]
  have z0 := ht _ main
  have w0 : w = 0 := by
    ext i a
    exact congrFun z0 (.inl (i, a))
  have s0 : s = 0 := congrFun z0 (.inr ())
  refine ⟨r, fun i a ↦ ?_⟩
  rw [hw, w0, s0]
  rcases i with i | i <;> simp [one_on]

/-! ### All sizes -/

private theorem reindex (e : ι ≃ κ) {b : ι → ι → ι → ℚ} (h : IsBlock b) :
    IsBlock fun a i j ↦ b (e.symm a) (e.symm i) (e.symm j) where
  diag _ _ := h.diag ..
  alt _ _ _ := h.alt ..
  one _ _ _ := h.one ..
  ker x hx := by
    obtain ⟨c, hc⟩ := h.ker (fun i a ↦ x (e i) (e a)) fun i j k ↦ by
      have := hx (e i) (e j) (e k)
      rw [← Equiv.sum_comp e] at this
      simpa using this
    refine ⟨c, fun i a ↦ ?_⟩
    simpa using hc (e.symm i) (e.symm a)

private theorem isBlock9 : IsBlock b9 where
  diag a i := by
    have : ∀ a i : Fin 9, z9 a i i = 0 := by decide
    simp [b9, this]
  alt a i j := by
    have : ∀ a i j : Fin 9, z9 a i j = -z9 a j i := by decide
    rw [b9, b9, this a i j, Int.cast_neg]
  one i j k := by
    have : ∀ i j k : Fin 9, z9 i j k + z9 j k i + z9 k i j = 0 := by decide
    change (z9 i j k : ℚ) + z9 j k i + z9 k i j = 0
    exact_mod_cast this i j k
  ker := ker9

theorem blockLemma : BlockLemma := by
  intro k
  induction k with
  | zero => exact ⟨b9, isBlock9⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨b', hb'⟩ := join b hb (by rw [Fintype.card_fin]; omega) b9 isBlock9
    exact ⟨_, reindex (finSumFinEquiv (m := 9 * (k + 1)) (n := 9)) hb'⟩

end Threshold
