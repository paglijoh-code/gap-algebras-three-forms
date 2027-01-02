import Threshold.Jacobian
import Threshold.LocIso
import Threshold.Open
import Threshold.Points
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The bridge. A polynomial map of affine spaces whose derivative at `x` is bijective, and
which is injective on field-valued solutions near `x`, is a pointed local isomorphism from the
pulled back system to the system. This is the only place where étale maps are used. -/

open MvPolynomial

namespace Threshold

/-- The system `E` pulled back along the polynomial map `F`. -/
noncomputable def pull {σ τ : Type} (F : τ → MvPolynomial σ ℚ) (E : Set (MvPolynomial τ ℚ)) :
    Set (MvPolynomial σ ℚ) := aeval F '' E

/-- The derivative of `F` at `x`. -/
noncomputable def deriv {σ τ : Type} [Fintype σ] (F : τ → MvPolynomial σ ℚ) (x : σ → ℚ)
    (v : σ → ℚ) (i : τ) : ℚ := ∑ j, eval x (pderiv j (F i)) * v j

theorem locIso_of_deriv {σ τ : Type} [Fintype σ] [Fintype τ] (F : τ → MvPolynomial σ ℚ)
    (E : Set (MvPolynomial τ ℚ)) (x : σ → ℚ) (hD : Function.Bijective (deriv F x))
    (δ : MvPolynomial σ ℚ) (hδ : eval x δ ≠ 0)
    (hinj : ∀ (K : Type) [Field K] [Algebra ℚ K] (y y' : σ → K),
      Sol E K (fun i ↦ aeval y (F i)) → aeval y δ ≠ 0 → aeval y' δ ≠ 0 →
      (∀ i, aeval y (F i) = aeval y' (F i)) → y = y')
    (a : Sys (pull F E) →ₐ[ℚ] ℚ) (b : Sys E →ₐ[ℚ] ℚ)
    (ha : ∀ i, a (Ideal.Quotient.mk _ (X i)) = x i)
    (hb : ∀ i, b (Ideal.Quotient.mk _ (X i)) = eval x (F i)) : LocIso a b := by
  classical
  -- a square Jacobian
  let D : (σ → ℚ) →ₗ[ℚ] (τ → ℚ) :=
    Matrix.mulVecLin (Matrix.of fun i j ↦ eval x (pderiv j (F i)))
  have hD' : Function.Bijective D := hD
  have card : Fintype.card σ = Fintype.card τ := by
    simpa using (LinearEquiv.ofBijective D hD').finrank_eq
  let e : σ ≃ τ := Fintype.equivOfCardEq card
  let F' : σ → MvPolynomial σ ℚ := fun i ↦ F (e i)
  have hJ : eval x (jac F') ≠ 0 := by
    intro h0
    rw [jac, RingHom.map_det] at h0
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine hv (hD'.1 (?_ : D v = D 0))
    rw [map_zero]
    ext i
    have := congrFun h (e.symm i)
    simpa [F', D, Matrix.mulVec, dotProduct] using this
  let d := jac F' * δ
  let m : MvPolynomial σ ℚ →ₐ[ℚ] Sys (pull F E) := Ideal.Quotient.mkₐ ℚ _
  let S := Localization.Away (m d)
  let j : MvPolynomial σ ℚ →ₐ[ℚ] S := (IsScalarTower.toAlgHom ℚ _ S).comp m
  have hm : ∀ p, a (m p) = eval x p := by
    intro p
    have : a.comp m = aeval x := by ext i; simp [m, ha]
    exact congrArg (fun r : MvPolynomial σ ℚ →ₐ[ℚ] ℚ ↦ r p) this
  have nz : a (m d) ≠ 0 := by rw [hm, map_mul]; exact mul_ne_zero hJ hδ
  have hjF : ∀ p : MvPolynomial τ ℚ, aeval (fun i ↦ j (F i)) p = j (aeval F p) := by
    intro p
    have : aeval (fun i ↦ j (F i)) = j.comp (aeval F) := by ext i; simp
    rw [this]; rfl
  have sol : Sol E S fun i ↦ j (F i) := by
    intro f hf
    rw [hjF]
    change algebraMap (Sys (pull F E)) S (Ideal.Quotient.mk (Ideal.span (pull F E)) (aeval F f)) = 0
    have h0 : aeval F f ∈ Ideal.span (pull F E) := Ideal.subset_span ⟨f, hf, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h0, map_zero]
  let φ : Sys E →ₐ[ℚ] S := sol.hom
  have φe : ∀ p : MvPolynomial τ ℚ, φ (Ideal.Quotient.mk _ p) = j (aeval F p) := fun p ↦ hjF p
  have uj : IsUnit (j d) := IsLocalization.Away.algebraMap_isUnit (m d)
  have uδ : IsUnit (j δ) := isUnit_of_dvd_unit (map_dvd j (dvd_mul_left δ (jac F'))) uj
  have ren : ∀ p : MvPolynomial σ ℚ, aeval F (rename e p) = aeval F' p := fun p ↦ by rw [aeval_rename]; rfl
  have et : φ.toRingHom.Etale := by
    refine etale_aux F' d (dvd_mul_right _ _)
      ((Ideal.Quotient.mk (Ideal.span E)).comp (rename e : _ →ₐ[ℚ] _).toRingHom) ?_ j.toRingHom
      φ.toRingHom ?_ uj ?_ ?_ ?_
    · exact Ideal.Quotient.mk_surjective.comp (rename_surjective e e.surjective)
    · intro p
      change φ (Ideal.Quotient.mk _ (rename e p)) = _
      rw [φe, ren]; rfl
    · intro B _ g c hg hc
      have kill : ∀ p ∈ Ideal.span (pull F E), g p = 0 := by
        have : Ideal.span (pull F E) ≤ RingHom.ker g := by
          rw [Ideal.span_le]
          rintro _ ⟨f, hf, rfl⟩
          change g _ = 0
          have h1 := hc (rename e.symm f)
          rw [← ren, rename_rename] at h1
          simp only [Equiv.self_comp_symm, rename_id_apply] at h1
          rw [h1]
          change c (Ideal.Quotient.mk _ (rename e (rename e.symm f))) = 0
          rw [rename_rename]
          simp only [Equiv.self_comp_symm, rename_id_apply]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf), map_zero]
        exact fun p hp ↦ this hp
      let g₁ : Sys (pull F E) →+* B := Ideal.Quotient.lift _ g kill
      have h1 : IsUnit (g₁ (m d)) := hg
      exact ⟨IsLocalization.Away.lift (m d) h1, fun p ↦ IsLocalization.Away.lift_eq (m d) h1 (m p)⟩
    · intro B _ g g' h
      refine IsLocalization.ringHom_ext (Submonoid.powers (m d)) (Ideal.Quotient.ringHom_ext ?_)
      exact RingHom.ext h
    · have h1 : Algebra.FiniteType ℚ S := by
        have : Algebra.FiniteType (Sys (pull F E)) S := by
          have := Algebra.Etale.of_isLocalizationAway (A := S) (m d)
          infer_instance
        exact Algebra.FiniteType.trans (S := Sys (pull F E)) inferInstance this
      have h2 : j.toRingHom.comp C = algebraMap ℚ S := RingHom.ext_rat _ _
      rw [h2]; exact (RingHom.finiteType_algebraMap).mpr h1
  have inj : PointInj φ.toRingHom := by
    intro K _ f g h
    let _ : Algebra ℚ K := (f.comp (algebraMap ℚ S)).toAlgebra
    let f' : S →ₐ[ℚ] K := { f with commutes' := fun _ ↦ rfl }
    have hg : g.comp (algebraMap ℚ S) = algebraMap ℚ K := RingHom.ext_rat _ _
    let g' : S →ₐ[ℚ] K := { g with commutes' := fun r ↦ congrArg (fun q : ℚ →+* K ↦ q r) hg }
    have ev : ∀ (q : S →ₐ[ℚ] K) p, aeval (fun i ↦ q (j (X i))) p = q (j p) := by
      intro q p
      have : aeval (fun i ↦ q (j (X i))) = q.comp j := by ext i; simp
      rw [this]; rfl
    have hu : ∀ q : S →ₐ[ℚ] K, aeval (fun i ↦ q (j (X i))) δ ≠ 0 := by
      intro q
      rw [ev]
      exact (uδ.map q).ne_zero
    have hF : ∀ i, f' (j (F i)) = g' (j (F i)) := by
      intro i
      have := congrArg (fun q : Sys E →+* K ↦ q (Ideal.Quotient.mk _ (X i))) h
      change f (φ _) = g (φ _) at this
      rw [φe, aeval_X] at this; exact this
    have key := hinj K (fun i ↦ f' (j (X i))) (fun i ↦ g' (j (X i))) (by
        intro p hp
        have h1 : aeval (fun i ↦ aeval (fun i ↦ f' (j (X i))) (F i)) p =
            f' (aeval (fun i ↦ j (F i)) p) := by
          have : aeval (fun i ↦ aeval (fun i ↦ f' (j (X i))) (F i)) =
              f'.comp (aeval fun i ↦ j (F i)) := by ext i; simp [ev]
          rw [this]; rfl
        rw [h1, sol p hp, map_zero]) (hu f') (hu g') (fun i ↦ by rw [ev, ev]; exact hF i)
    refine IsLocalization.ringHom_ext (Submonoid.powers (m d)) (Ideal.Quotient.ringHom_ext ?_)
    refine RingHom.ext fun p ↦ ?_
    change f' (j p) = g' (j p)
    rw [← ev, ← ev, key]
  obtain ⟨q, hq⟩ := exists_point nz
  have h1 : LocIso a q := LocIso.away q hq
  have h2 : q.comp φ = b := sys_hom_ext fun i ↦ by
    change q (φ _) = _
    rw [φe, aeval_X, hb]
    exact (hq _).trans (hm _)
  have h3 := locIso_of_etale φ et inj q
  rw [h2] at h3
  exact h1.trans h3

end Threshold
