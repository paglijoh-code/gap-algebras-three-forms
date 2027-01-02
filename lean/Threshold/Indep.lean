import Threshold.Frame
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Two small facts used by several modules: the bivectors of a good block are linearly
independent, and a linear system which is injective at a rational point stays injective where
one polynomial is a unit. -/

open MvPolynomial

namespace Threshold

/-- The bivectors `b_a` of a good block are linearly independent. -/
theorem IsBlock.indep {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {b : ι → ι → ι → ℚ}
    (h : IsBlock b) (y : ι → ℚ) (hy : ∀ i j, ∑ a, y a * b a i j = 0) : y = 0 := by
  obtain ⟨i₀, j₀, hij⟩ := exists_pair_ne ι
  have key : ∀ i j k, ∑ a, (if i = i₀ then y a else 0) * b a j k = 0 := by
    intro i j k
    split_ifs
    · exact hy j k
    · simp
  obtain ⟨c, hc⟩ := h.ker (fun i a ↦ if i = i₀ then y a else 0) fun i j k ↦ by
    simp only [Finset.sum_add_distrib, key, add_zero]
  have c0 : c = 0 := by simpa [hij.symm] using (hc j₀ j₀).symm
  ext a
  simpa [c0] using hc i₀ a

/-- A rational matrix without kernel, perturbed: if `M` is a matrix of polynomials whose value at
`x` is injective, then `M(y) z = 0` forces `z = 0` in every ring in which one polynomial, nonzero
at `x`, is a unit at `y`. -/
theorem exists_unit_of_injective {σ m n : Type} [Fintype m] [Fintype n]
    (M : m → n → MvPolynomial σ ℚ) (x : σ → ℚ)
    (h : ∀ z : n → ℚ, (∀ i, ∑ j, eval x (M i j) * z j = 0) → z = 0) :
    ∃ δ : MvPolynomial σ ℚ, eval x δ ≠ 0 ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : σ → A) (z : n → A), IsUnit (aeval y δ) →
        (∀ i, ∑ j, aeval y (M i j) * z j = 0) → z = 0 := by
  classical
  let M0 : Matrix m n ℚ := Matrix.of fun i j ↦ eval x (M i j)
  have ker : LinearMap.ker (Matrix.toLin' M0) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    exact h z fun i ↦ by simpa [M0, Matrix.mulVec, dotProduct] using congrFun hz i
  obtain ⟨g, hg⟩ := (Matrix.toLin' M0).exists_leftInverse_of_injective ker
  let N : Matrix n m ℚ := LinearMap.toMatrix' g
  have hN : N * M0 = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  let D : Matrix n n (MvPolynomial σ ℚ) := N.map C * Matrix.of M
  refine ⟨D.det, ?_, fun A _ _ y z u hz ↦ ?_⟩
  · have : (eval x).mapMatrix D = 1 := by
      rw [← hN]; ext i j; simp [D, M0, Matrix.mul_apply]
    rw [RingHom.map_det, this, Matrix.det_one]; exact one_ne_zero
  · let E : Matrix n n A := (aeval y : MvPolynomial σ ℚ →ₐ[ℚ] A).toRingHom.mapMatrix D
    have uE : IsUnit E.det := by rw [← RingHom.map_det]; exact u
    have hE : E.mulVec z = 0 := by
      have : E = (N.map (algebraMap ℚ A)) * Matrix.of fun i j ↦ aeval y (M i j) := by
        ext i j; simp [E, D, Matrix.mul_apply]
      rw [this, ← Matrix.mulVec_mulVec]
      have h0 : (Matrix.of fun i j ↦ aeval y (M i j)).mulVec z = 0 := by
        ext i; exact hz i
      rw [h0, Matrix.mulVec_zero]
    have := congrArg E⁻¹.mulVec hE
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ uE, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this

end Threshold
