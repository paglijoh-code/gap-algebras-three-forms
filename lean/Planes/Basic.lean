import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Determinant

/-! # Three-forms, critical planes and their index

Paper: `papers/planes/main.tex`. An oriented three-plane is given by an orthonormal frame
`p : Fin 3 → E` that spans it. Its tangent space is `(W^⊥)³`: the triple `x` stands for the
velocity of the planes spanned by `p i + t x i`. -/

namespace Planes
open Module

/-- Euclidean `ℝ⁷`. -/
abbrev E7 := EuclideanSpace ℝ (Fin 7)

section Form
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `ω(x, y, z)`. -/
def tri (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (x y z : E) : ℝ := ω ![x, y, z]

variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ)

omit [AddCommGroup E] [Module ℝ E] in
private lemma up (x y z t : E) : Function.update ![x, y, z] 0 t = ![t, y, z] := by
  ext i; fin_cases i <;> rfl

lemma tri_add1 (x x' y z : E) : tri ω (x + x') y z = tri ω x y z + tri ω x' y z := by
  have h := ω.map_update_add ![x, y, z] 0 x x'
  rwa [up, up, up] at h
lemma tri_smul1 (c : ℝ) (x y z : E) : tri ω (c • x) y z = c * tri ω x y z := by
  have h := ω.map_update_smul ![x, y, z] 0 c x
  rwa [up, up] at h
lemma tri_swap12 (x y z : E) : tri ω y x z = - tri ω x y z := by
  have := ω.map_swap ![x, y, z] (show (0 : Fin 3) ≠ 1 by decide)
  rw [tri, tri, ← this]; congr 1; ext i; fin_cases i <;> rfl
lemma tri_swap23 (x y z : E) : tri ω x z y = - tri ω x y z := by
  have := ω.map_swap ![x, y, z] (show (1 : Fin 3) ≠ 2 by decide)
  rw [tri, tri, ← this]; congr 1; ext i; fin_cases i <;> rfl
lemma tri_rot (x y z : E) : tri ω y z x = tri ω x y z := by
  rw [tri_swap23, tri_swap12, neg_neg]
lemma tri_add2 (x y y' z : E) : tri ω x (y + y') z = tri ω x y z + tri ω x y' z := by
  rw [← tri_rot ω x (y + y') z, tri_add1, tri_rot ω x y z, tri_rot ω x y' z]
lemma tri_smul2 (c : ℝ) (x y z : E) : tri ω x (c • y) z = c * tri ω x y z := by
  rw [← tri_rot, ← tri_rot ω x y z, tri_smul1]
lemma tri_add3 (x y z z' : E) : tri ω x y (z + z') = tri ω x y z + tri ω x y z' := by
  rw [tri_rot ω (z + z') x y, tri_add1, ← tri_rot ω z x y, ← tri_rot ω z' x y]
lemma tri_smul3 (c : ℝ) (x y z : E) : tri ω x y (c • z) = c * tri ω x y z := by
  rw [tri_rot ω (c • z) x y, tri_smul1, ← tri_rot ω z x y]
@[simp] lemma tri_self12 (x z : E) : tri ω x x z = 0 := by linarith [tri_swap12 ω x x z]
@[simp] lemma tri_self23 (x z : E) : tri ω z x x = 0 := by linarith [tri_swap23 ω z x x]
@[simp] lemma tri_self13 (x z : E) : tri ω x z x = 0 := by rw [tri_swap23, tri_self12, neg_zero]
@[simp] lemma tri_zero1 (y z : E) : tri ω 0 y z = 0 := by simpa using tri_smul1 ω 0 0 y z
@[simp] lemma tri_zero2 (y z : E) : tri ω y 0 z = 0 := by simpa using tri_smul2 ω 0 y 0 z
@[simp] lemma tri_zero3 (y z : E) : tri ω y z 0 = 0 := by simpa using tri_smul3 ω 0 y z 0

/-- `e^{ijk}`. -/
noncomputable def cov (i j k : Fin 7) : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun a => (EuclideanSpace.proj (![i, j, k] a) : E7 →L[ℝ] ℝ).toLinearMap)

/-- The octonionic form (1.2), with coordinates numbered from `0`. -/
noncomputable def octo : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  cov 0 1 2 + cov 0 3 4 + cov 1 3 5 + cov 2 3 6 + cov 1 4 6 - cov 0 5 6 - cov 2 4 5

/-- `ω` is positive: `ω = A^* φ` with `det A > 0`. -/
def Positive (ω : E7 [⋀^Fin 3]→ₗ[ℝ] ℝ) : Prop :=
  ∃ A : E7 →ₗ[ℝ] E7, 0 < LinearMap.det A ∧ ω = octo.compLinearMap A

end Form

section Plane
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) (p : Fin 3 → E)

/-- The plane spanned by a frame. -/
abbrev span (p : Fin 3 → E) : Submodule ℝ E := Submodule.span ℝ (Set.range p)

/-- The tangent space at the plane of the frame `p`. -/
abbrev Tan := Fin 3 → (span p)ᗮ

/-- The bilinear form of the Hessian in Lemma 2.2. -/
noncomputable def hessBilin : LinearMap.BilinMap ℝ (Tan p) ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -tri ω (p 0) (p 1) (p 2) * ∑ i, inner ℝ (x i : E) (y i)
      + 2 * (tri ω (p 0) (x 1) (y 2) + tri ω (p 1) (x 2) (y 0) + tri ω (p 2) (x 0) (y 1)))
    (fun x x' y => by
      simp only [Pi.add_apply, Submodule.coe_add, inner_add_left, tri_add2, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, Submodule.coe_smul, real_inner_smul_left, tri_smul2,
        ← Finset.mul_sum, smul_eq_mul]
      ring)
    (fun x y y' => by
      simp only [Pi.add_apply, Submodule.coe_add, inner_add_right, tri_add3, Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, Submodule.coe_smul, real_inner_smul_right, tri_smul3,
        ← Finset.mul_sum, smul_eq_mul]
      ring)

/-- The quadratic form `H` of Lemma 2.2. By `Planes.hessian` it is the Hessian of the height at a
critical plane. -/
noncomputable def hess : QuadraticForm ℝ (Tan p) := (hessBilin ω p).toQuadraticMap

lemma hess_apply (x : Tan p) : hess ω p x = -tri ω (p 0) (p 1) (p 2) * ∑ i, inner ℝ (x i : E) (x i)
    + 2 * (tri ω (p 0) (x 1) (x 2) + tri ω (p 1) (x 2) (x 0) + tri ω (p 2) (x 0) (x 1)) := rfl

/-- The index: the number of negative squares of the Hessian. -/
noncomputable def index : ℕ := sigNeg (hess ω p)

end Plane

section Lin
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {S : Type*} [AddCommGroup S] [Module ℝ S]

/-- Lemma 2.3, second half. The form need not be nondegenerate. -/
lemma sigNeg_le (Q : QuadraticForm ℝ V) (g : S →ₗ[ℝ] V) (hg : Function.Injective g)
    (h : ∀ s, 0 ≤ Q (g s)) : sigNeg Q + finrank ℝ S ≤ finrank ℝ V := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := LinearMap.range g) (by
    rintro _ ⟨s, rfl⟩; simpa using h s)
  rwa [LinearMap.finrank_range_of_inj hg, sigPos_neg] at this

lemma sigPos_le (Q : QuadraticForm ℝ V) (g : S →ₗ[ℝ] V) (hg : Function.Injective g)
    (h : ∀ s, Q (g s) ≤ 0) : sigPos Q + finrank ℝ S ≤ finrank ℝ V := by
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := LinearMap.range g) (by
    rintro _ ⟨s, rfl⟩; exact h s)
  rwa [LinearMap.finrank_range_of_inj hg] at this

end Lin

end Planes
