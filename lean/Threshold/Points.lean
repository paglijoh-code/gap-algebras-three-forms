import Threshold.Basic

/-! Pointed local isomorphisms from points. A system of polynomial equations is handled through
its solutions in all commutative `ℚ`-algebras, so that no later module has to compare ideals. -/

open MvPolynomial

namespace Threshold

/-- Two systems with units `δ`, `δ'` inverted have naturally the same solutions, and the rational
solutions `a`, `b` correspond. The maps `F`, `G` need not be given by polynomials. -/
theorem locIso_of_points {σ τ : Type} {E : Set (MvPolynomial σ ℚ)} {E' : Set (MvPolynomial τ ℚ)}
    (δ : MvPolynomial σ ℚ) (δ' : MvPolynomial τ ℚ)
    (F : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (σ → A) → τ → A)
    (G : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (τ → A) → σ → A)
    (hF : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A), Sol E A x → IsUnit (aeval x δ) →
      Sol E' A (F A x) ∧ IsUnit (aeval (F A x) δ') ∧ G A (F A x) = x)
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : τ → A), Sol E' A y → IsUnit (aeval y δ') →
      Sol E A (G A y) ∧ IsUnit (aeval (G A y) δ) ∧ F A (G A y) = y)
    (nF : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (x : σ → A), Sol E A x → IsUnit (aeval x δ) → F B (φ ∘ x) = φ ∘ F A x)
    (nG : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (y : τ → A), Sol E' A y → IsUnit (aeval y δ') → G B (φ ∘ y) = φ ∘ G A y)
    (a : Sys E →ₐ[ℚ] ℚ) (b : Sys E' →ₐ[ℚ] ℚ)
    (ha : IsUnit (aeval (fun i ↦ a (Ideal.Quotient.mk _ (X i))) δ))
    (hab : F ℚ (fun i ↦ a (Ideal.Quotient.mk _ (X i))) = fun i ↦ b (Ideal.Quotient.mk _ (X i))) :
    LocIso a b := by
  -- homomorphisms out of a localized system
  have ev : ∀ {ρ : Type} {D : Set (MvPolynomial ρ ℚ)} {C : Type} [CommRing C] [Algebra ℚ C]
      (φ : Sys D →ₐ[ℚ] C) (p : MvPolynomial ρ ℚ),
      aeval (fun i ↦ φ (Ideal.Quotient.mk _ (X i))) p = φ (Ideal.Quotient.mk _ p) := by
    intro ρ D C _ _ φ p
    have : aeval (fun i ↦ φ (Ideal.Quotient.mk _ (X i))) =
        φ.comp (Ideal.Quotient.mkₐ ℚ (Ideal.span D)) := by ext i; simp
    rw [this]; rfl
  let d : Sys E := Ideal.Quotient.mk _ δ
  let d' : Sys E' := Ideal.Quotient.mk _ δ'
  let S := Localization.Away d
  let T := Localization.Away d'
  let ι : Sys E →ₐ[ℚ] S := IsScalarTower.toAlgHom ℚ _ _
  let κ : Sys E' →ₐ[ℚ] T := IsScalarTower.toAlgHom ℚ _ _
  let x : σ → S := fun i ↦ ι (Ideal.Quotient.mk _ (X i))
  let y : τ → T := fun i ↦ κ (Ideal.Quotient.mk _ (X i))
  have hx : Sol E S x := sol_of_hom ι
  have hy : Sol E' T y := sol_of_hom κ
  have ux : IsUnit (aeval x δ) := by
    rw [ev ι]; exact IsLocalization.Away.algebraMap_isUnit d
  have uy : IsUnit (aeval y δ') := by
    rw [ev κ]; exact IsLocalization.Away.algebraMap_isUnit d'
  obtain ⟨s1, u1, r1⟩ := hF S x hx ux
  obtain ⟨s2, u2, r2⟩ := hG T y hy uy
  let f : S →ₐ[ℚ] T := IsLocalization.liftAlgHom (M := Submonoid.powers d) (f := s2.hom) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    exact u2.pow n)
  let g : T →ₐ[ℚ] S := IsLocalization.liftAlgHom (M := Submonoid.powers d') (f := s1.hom) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    exact u1.pow n)
  have fι : ∀ z, f (ι z) = s2.hom z := fun z ↦ by simp [f, ι]
  have gκ : ∀ z, g (κ z) = s1.hom z := fun z ↦ by simp [g, κ]
  have fx : f ∘ x = G T y := by ext i; simp [x, fι]
  have gy : g ∘ y = F S x := by ext i; simp [y, gκ]
  have extS : ∀ {C : Type} [CommRing C] [Algebra ℚ C] (p q : S →ₐ[ℚ] C), p ∘ x = q ∘ x → p = q := by
    intro C _ _ p q h
    refine IsLocalization.algHom_ext (Submonoid.powers d) ?_
    exact sys_hom_ext fun i ↦ congrFun h i
  have extT : ∀ {C : Type} [CommRing C] [Algebra ℚ C] (p q : T →ₐ[ℚ] C), p ∘ y = q ∘ y → p = q := by
    intro C _ _ p q h
    refine IsLocalization.algHom_ext (Submonoid.powers d') ?_
    exact sys_hom_ext fun i ↦ congrFun h i
  have gf : g.comp f = AlgHom.id ℚ S := extS _ _ (by
    rw [AlgHom.coe_comp, Function.comp_assoc, fx, ← nG T S g y hy uy, gy, r1]; rfl)
  have fg : f.comp g = AlgHom.id ℚ T := extT _ _ (by
    rw [AlgHom.coe_comp, Function.comp_assoc, gy, ← nF S T f x hx ux, fx, r2]; rfl)
  let e : S ≃ₐ[ℚ] T := AlgEquiv.ofAlgHom f g fg gf
  let q : S →ₐ[ℚ] ℚ := IsLocalization.liftAlgHom (M := Submonoid.powers d) (f := a) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    rw [ev a] at ha
    exact ha.pow n)
  have qι : ∀ z, q (ι z) = a z := fun z ↦ by simp [q, ι]
  refine ⟨d, d', e, q, qι, fun z ↦ ?_⟩
  have : q.comp (g.comp κ) = b := sys_hom_ext fun i ↦ by
    change q (g (y i)) = _
    have h1 : g (y i) = F S x i := congrFun gy i
    have h2 := congrFun (nF S ℚ q x hx ux) i
    have h3 : q ∘ x = fun i ↦ a (Ideal.Quotient.mk _ (X i)) := by ext i; exact qι _
    rw [h3, hab] at h2
    rw [h1]; exact h2.symm
  exact congrArg (fun r : Sys E' →ₐ[ℚ] ℚ ↦ r z) this

/-! ### Points of the law scheme -/

section Law
variable {V W Z : Type} [Fintype W] {A : Type} [CommRing A] [Algebra ℚ A]

/-- A solution of the law equations is a pair of brackets satisfying Jacobi. -/
theorem sol_law_iff (x : Coord V W Z → A) : Sol (lawEqs ℚ V W Z) A x ↔
    (∀ i w, x (.inl (i, i, w)) = 0) ∧
    (∀ i j w, x (.inl (i, j, w)) + x (.inl (j, i, w)) = 0) ∧
    ∀ u v t z, cyc (fun i j w ↦ x (.inl (i, j, w))) (fun i w z ↦ x (.inr (i, w, z))) u v t z
      = 0 := by
  have hc : ∀ u v t z, aeval x (cyc (genB ℚ V W Z) (genC ℚ V W Z) u v t z) =
      cyc (fun i j w ↦ x (.inl (i, j, w))) (fun i w z ↦ x (.inr (i, w, z))) u v t z := by
    intro u v t z; simp [cyc, genB, genC]
  constructor
  · intro h
    refine ⟨fun i w ↦ ?_, fun i j w ↦ ?_, fun u v t z ↦ ?_⟩
    · simpa [genB] using h _ (.inl (.inl ⟨i, w, rfl⟩))
    · simpa [genB] using h _ (.inl (.inr ⟨i, j, w, rfl⟩))
    · rw [← hc]; exact h _ (.inr ⟨u, v, t, z, rfl⟩)
  · rintro ⟨h1, h2, h3⟩ f ((⟨i, w, rfl⟩ | ⟨i, j, w, rfl⟩) | ⟨u, v, t, z, rfl⟩)
    · simpa [genB] using h1 i w
    · simpa [genB] using h2 i j w
    · rw [hc]; exact h3 u v t z
end Law

end Threshold
