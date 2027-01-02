import Threshold.Frame

/-! Removing the frames from a solution of the pulled back law equations. Solutions of the pulled
back system are parameters whose brackets satisfy Jacobi, and a change of basis moves the two
frames of the second bracket into the first bracket. -/

open MvPolynomial

namespace Threshold

/-! ### Change of frames in the Jacobi identity -/

section
variable {V Z A : Type} [Fintype V] [CommRing A]

/-- The first bracket in new frames. -/
def tr (g k : Matrix V V A) (B : V → V → V → A) (a b c : V) : A :=
  ∑ u, ∑ v, ∑ w, g a u * g b v * k c w * B u v w

theorem tr_self {g k : Matrix V V A} {B : V → V → V → A} (h0 : ∀ u w, B u u w = 0)
    (h : ∀ u v w, B u v w + B v u w = 0) (a c : V) : tr g k B a a c = 0 := by
  classical
  let f : V × V → A := fun p ↦ ∑ w, g a p.1 * g a p.2 * k c w * B p.1 p.2 w
  have e : tr g k B a a c = ∑ p, f p := by rw [Fintype.sum_prod_type]; rfl
  rw [e]
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun p _ ↦ ?_) (fun p _ hp e ↦ hp ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun p _ ↦ p.swap_swap)
  · change (∑ w, g a p.1 * g a p.2 * k c w * B p.1 p.2 w) +
      ∑ w, g a p.2 * g a p.1 * k c w * B p.2 p.1 w = 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    linear_combination g a p.1 * g a p.2 * k c w * h p.1 p.2 w
  · have : p.2 = p.1 := congrArg Prod.fst e
    exact Finset.sum_eq_zero fun w _ ↦ by rw [this, h0, mul_zero]

theorem tr_alt {g k : Matrix V V A} {B : V → V → V → A} (h : ∀ u v w, B u v w + B v u w = 0)
    (a b c : V) : tr g k B a b c + tr g k B b a c = 0 := by
  unfold tr
  rw [Finset.sum_comm (γ := V), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  linear_combination g a v * g b u * k c w * h v u w

/-- One of the three terms of the Jacobi identity. -/
def jterm (b : V → V → V → A) (C : V → V → Z → A) (u v t : V) (z : Z) : A :=
  ∑ w, b v t w * C u w z

theorem cyc_eq (b : V → V → V → A) (C : V → V → Z → A) (u v t : V) (z : Z) :
    cyc b C u v t z = jterm b C u v t z + jterm b C v t u z + jterm b C t u v z := by
  simp only [cyc, jterm, Finset.sum_add_distrib]

theorem jterm_frame [DecidableEq V] {g g' k : Matrix V V A} {d : A} (hg : g' * g = d • 1)
    (S : Z → Matrix V V A) (B : V → V → V → A) (a b c : V) (z : Z) :
    ∑ u, ∑ v, ∑ t, g' a u * g' b v * g' c t * jterm B (fun u w z ↦ (g * S z * k) u w) u v t z =
      d * jterm (tr g' k B) (fun u w z ↦ S z u w) a b c z := by
  have h : ∀ w, ∑ u, g' a u * (g * S z * k) u w = d * ∑ e, S z a e * k e w := by
    intro w
    have : g' * (g * S z * k) = d • (S z * k) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul]
    simpa [Matrix.mul_apply, Matrix.smul_apply] using congrFun (congrFun this a) w
  calc _ = ∑ v, ∑ t, ∑ w, g' b v * g' c t * B v t w * ∑ u, g' a u * (g * S z * k) u w := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp only [jterm, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
    _ = _ := by
        simp only [h, jterm, tr, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ ↦ Finset.univ) (by simp)]
        conv_rhs =>
          rw [Finset.sum_comm]; enter [2, v]
          rw [Finset.sum_comm]; enter [2, t]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun t _ ↦
          Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring

/-- The Jacobi identity in new frames. -/
theorem cyc_frame [DecidableEq V] {g g' k : Matrix V V A} {d : A} (hg : g' * g = d • 1)
    (S : Z → Matrix V V A) (B : V → V → V → A) (a b c : V) (z : Z) :
    ∑ u, ∑ v, ∑ t, g' a u * g' b v * g' c t * cyc B (fun u w z ↦ (g * S z * k) u w) u v t z =
      d * cyc (tr g' k B) (fun u w z ↦ S z u w) a b c z := by
  simp only [cyc_eq, mul_add, Finset.sum_add_distrib]
  rw [← jterm_frame hg S B a b c z, ← jterm_frame hg S B b c a z, ← jterm_frame hg S B c a b z]
  congr 1
  · congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  · conv_rhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, u]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun u _ ↦ ?_]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
end

/-! ### Parameters with values in a ring -/

section
variable {n r : ℕ} {t : Fin n → Fin r} {π : Fin n → Fin n → Fin r × Fin r}
  {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (y : Par t π → A)

theorem map_parP (i ν) : φ (parP t π y i ν) = parP t π (φ ∘ y) i ν := by
  unfold parP; split_ifs <;> simp
theorem map_parG : (parG t π y).map φ = parG t π (φ ∘ y) := rfl
theorem map_parK : (parK t π y).map φ = parK t π (φ ∘ y) := by
  ext v w; simp only [parK, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
theorem map_parZ (ν) : (parZ t π y ν).map φ = parZ t π (φ ∘ y) ν := by
  ext v w; simp only [parZ, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
theorem map_sliceC (ν) : (sliceC t π y ν).map φ = sliceC t π (φ ∘ y) ν := by
  rw [sliceC, Matrix.map_add _ (map_add φ), Matrix.diagonal_map (map_zero φ), map_parZ]
  simp only [map_parP]; rfl
theorem map_frameC (ν) : (frameC t π y ν).map φ = frameC t π (φ ∘ y) ν := by
  rw [frameC, Matrix.map_mul, Matrix.map_mul, map_parG, map_sliceC, map_parK]; rfl

variable [Algebra ℚ A]

theorem aeval_frame_inr (v w ν) :
    aeval y (frame t π (.inr (v, w, ν))) = frameC t π y ν v w := by
  have h := congrFun (congrFun (map_frameC (t := t) (π := π)
    (aeval y : MvPolynomial (Par t π) ℚ →ₐ[ℚ] A).toRingHom X ν) v) w
  have e : ((aeval y : MvPolynomial (Par t π) ℚ →ₐ[ℚ] A).toRingHom ∘ X) = y := by
    ext i; exact aeval_X y i
  rw [e] at h; exact h

theorem aeval_frame_inl (u v w) : aeval y (frame t π (.inl (u, v, w))) = parB t π y u v w :=
  aeval_X _ _

/-- Solutions of the pulled back system are solutions of the system at the image. -/
theorem sol_pull_iff {σ τ : Type} (F : τ → MvPolynomial σ ℚ) (E : Set (MvPolynomial τ ℚ))
    (y : σ → A) : Sol (pull F E) A y ↔ Sol E A fun i ↦ aeval y (F i) := by
  have h : ∀ f : MvPolynomial τ ℚ, aeval y (aeval F f) = aeval (fun i ↦ aeval y (F i)) f := by
    intro f
    have : (aeval y : MvPolynomial σ ℚ →ₐ[ℚ] A).comp (aeval F) =
        aeval (R := ℚ) fun i ↦ aeval y (F i) := by ext i; simp
    exact congrArg (fun q : MvPolynomial τ ℚ →ₐ[ℚ] A ↦ q f) this
  simp only [Sol, pull, Set.forall_mem_image, h]

end
end Threshold
