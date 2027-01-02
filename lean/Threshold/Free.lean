import Threshold.Glue

/-! Pointed local isomorphisms up to free coordinates, from points. This is the form in which
`Residual`, `Presentation` and `Geometry` are proved. -/

open MvPolynomial

namespace Threshold

/-- The constants of a polynomial ring. -/
noncomputable def freeC (A : Type) [CommRing A] [Algebra ℚ A] (s : ℕ) :
    A →ₐ[ℚ] MvPolynomial (Fin s) A := IsScalarTower.toAlgHom ℚ A _

/-- A ring with the universal property of `A` with free coordinates `ξ`. -/
theorem locIso_free {A B ρ : Type} [Fintype ρ] [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    {a : A →ₐ[ℚ] ℚ} {b : B →ₐ[ℚ] ℚ} (ι : A →ₐ[ℚ] B) (ξ : ρ → B) (c : ρ → ℚ)
    (g : B →ₐ[ℚ] MvPolynomial (Fin (Fintype.card ρ)) A) (gι : ∀ z, g (ι z) = freeC A _ z)
    (gξ : ∀ j, g (ξ j) = X (Fintype.equivFin ρ j) + algebraMap ℚ _ (c j))
    (ext : ∀ p : B →ₐ[ℚ] B, (∀ z, p (ι z) = ι z) → (∀ j, p (ξ j) = ξ j) → p = AlgHom.id ℚ B)
    (ha : ∀ z, b (ι z) = a z) (hb : ∀ j, b (ξ j) = c j) :
    LocIso (zeroSec a (Fintype.card ρ)) b := by
  let e := Fintype.equivFin ρ
  let f : MvPolynomial (Fin (Fintype.card ρ)) A →ₐ[ℚ] B :=
    aevalTower ι fun j ↦ ξ (e.symm j) - algebraMap ℚ _ (c (e.symm j))
  have fC : ∀ z, f (C z) = ι z := fun z ↦ aevalTower_C _ _ _
  have fX : ∀ j, f (X j) = ξ (e.symm j) - algebraMap ℚ _ (c (e.symm j)) := fun j ↦ aevalTower_X _ _ _
  refine .of_equiv (AlgEquiv.ofAlgHom f g (ext _ (fun z ↦ ?_) fun j ↦ ?_) ?_) fun z ↦ ?_
  · rw [AlgHom.comp_apply, gι]; exact fC z
  · rw [AlgHom.comp_apply, gξ, map_add, fX, AlgHom.commutes, e.symm_apply_apply, sub_add_cancel]
  · refine algHom_ext' (AlgHom.ext fun z ↦ ?_) fun j ↦ ?_
    · change g (f (C z)) = C z
      rw [fC, gι]; rfl
    · change g (f (X j)) = X j
      rw [fX, map_sub, gξ, AlgHom.commutes, e.apply_symm_apply, add_sub_cancel_right]
  · change b (f z) = _
    induction z using MvPolynomial.induction_on with
    | C z => rw [fC, zeroSec_C, ha]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp, zeroSec_X, fX, map_sub, hb, AlgHom.commutes]; simp

section
variable {σ ρ : Type} {E : Set (MvPolynomial σ ℚ)}

/-- The system `E` with free coordinates `ρ`. -/
noncomputable def withFree (ρ : Type) (E : Set (MvPolynomial σ ℚ)) :
    Set (MvPolynomial (σ ⊕ ρ) ℚ) := rename Sum.inl '' E

theorem sol_withFree {A : Type} [CommRing A] [Algebra ℚ A] {x : σ ⊕ ρ → A} :
    Sol (withFree ρ E) A x ↔ Sol E A (x ∘ Sum.inl) := by
  simp only [Sol, withFree, Set.forall_mem_image, aeval_rename]

theorem hom_X {D : Type} [CommRing D] [Algebra ℚ D] {y : σ → D} (k : Sol E D y) (i) :
    k.hom (Ideal.Quotient.mk _ (X i)) = y i := by rw [Sol.hom_mk, aeval_X]

theorem hom_ext_apply {D : Type} [CommRing D] [Algebra ℚ D] (p q : Sys E →ₐ[ℚ] D)
    (h : ∀ i, p (Ideal.Quotient.mk _ (X i)) = q (Ideal.Quotient.mk _ (X i))) (z) : p z = q z := by
  rw [sys_hom_ext h]

theorem sol_mk : Sol E (Sys E) fun i ↦ Ideal.Quotient.mk (Ideal.span E) (X i) := by
  have h := sol_of_hom (AlgHom.id ℚ (Sys E))
  simp only [AlgHom.id_apply] at h
  exact h

theorem sol_inl : Sol E (Sys (withFree ρ E))
    fun i ↦ Ideal.Quotient.mk (Ideal.span (withFree ρ E)) (X (.inl i)) := by
  have h := sol_withFree.mp (sol_mk (E := withFree ρ E))
  simp only [Function.comp_def] at h
  exact h

theorem sol_free {D : Type} [CommRing D] [Algebra ℚ D] (ι : Sys E →ₐ[ℚ] D) (ξ : ρ → D) :
    Sol (withFree ρ E) D (Sum.elim (fun i ↦ ι (Ideal.Quotient.mk _ (X i))) ξ) :=
  sol_withFree.mpr (sol_of_hom ι)

theorem sol_free_hom {D : Type} [CommRing D] [Algebra ℚ D] (ι : Sys E →ₐ[ℚ] D) (ξ : ρ → D)
    (s1 : Sol E (Sys (withFree ρ E)) fun i ↦ Ideal.Quotient.mk _ (X (.inl i))) (z) :
    (sol_free ι ξ).hom (s1.hom z) = ι z := by
  refine hom_ext_apply ((sol_free ι ξ).hom.comp s1.hom) ι (fun i ↦ ?_) z
  rw [AlgHom.comp_apply, hom_X, hom_X]; rfl

/-- Free coordinates may be indexed by any finite type and marked anywhere. -/
theorem locIso_withFree [Fintype ρ] {x : σ → ℚ} (h : Sol E ℚ x) (c : ρ → ℚ)
    (h1 : Sol (withFree ρ E) ℚ (Sum.elim x c)) :
    LocIso (zeroSec h.hom (Fintype.card ρ)) h1.hom := by
  have s1 := sol_inl (ρ := ρ) (E := E)
  let ξ : ρ → MvPolynomial (Fin (Fintype.card ρ)) (Sys E) :=
    fun j ↦ X (Fintype.equivFin ρ j) + algebraMap ℚ _ (c j)
  have s2 := sol_free (freeC (Sys E) (Fintype.card ρ)) ξ
  have g1 : ∀ z, s2.hom (s1.hom z) = freeC (Sys E) (Fintype.card ρ) z := fun z ↦
    sol_free_hom (freeC (Sys E) (Fintype.card ρ)) ξ s1 z
  have g2 : ∀ j, s2.hom (Ideal.Quotient.mk _ (X (.inr j))) = ξ j := fun j ↦ hom_X s2 (.inr j)
  refine locIso_free s1.hom (fun j ↦ Ideal.Quotient.mk _ (X (.inr j))) c s2.hom g1 g2 (fun p hp hq ↦ sys_hom_ext ?_)
    (fun z ↦ hom_ext_apply (h1.hom.comp s1.hom) h.hom (fun i ↦ ?_) z) fun j ↦ hom_X _ _
  · rintro (i | j)
    · have := hp (Ideal.Quotient.mk _ (X i))
      rw [hom_X] at this; exact this
    · exact hq j
  · rw [AlgHom.comp_apply, hom_X, hom_X, hom_X]; rfl
end

/-- The criterion used for the three remaining comparisons. Solutions `x` of `E` with free
coordinates `w`, and solutions `y` of `E'`, correspond naturally where `δ` and `δ'` are units. -/
theorem locIso_of_points_free {σ τ ρ : Type} [Fintype ρ]
    {E : Set (MvPolynomial σ ℚ)} {E' : Set (MvPolynomial τ ℚ)}
    (δ : MvPolynomial (σ ⊕ ρ) ℚ) (δ' : MvPolynomial τ ℚ)
    (F : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (σ ⊕ ρ → A) → τ → A)
    (G : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (τ → A) → σ ⊕ ρ → A)
    (hF : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ ⊕ ρ → A), Sol E A (x ∘ Sum.inl) →
      IsUnit (aeval x δ) → Sol E' A (F A x) ∧ IsUnit (aeval (F A x) δ') ∧ G A (F A x) = x)
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : τ → A), Sol E' A y → IsUnit (aeval y δ') →
      Sol E A (G A y ∘ Sum.inl) ∧ IsUnit (aeval (G A y) δ) ∧ F A (G A y) = y)
    (nF : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (x : σ ⊕ ρ → A), IsUnit (aeval x δ) → F B (φ ∘ x) = φ ∘ F A x)
    (nG : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (y : τ → A), IsUnit (aeval y δ') → G B (φ ∘ y) = φ ∘ G A y)
    {x : σ → ℚ} {y : τ → ℚ} (h : Sol E ℚ x) (h' : Sol E' ℚ y) (c : ρ → ℚ)
    (hδ : aeval (Sum.elim x c) δ ≠ 0) (hxy : F ℚ (Sum.elim x c) = y) :
    LocIso (zeroSec h.hom (Fintype.card ρ)) h'.hom := by
  have h1 : Sol (withFree ρ E) ℚ (Sum.elim x c) := sol_withFree.mpr h
  have iso := locIso_withFree h c h1
  have e1 : (fun i ↦ h1.hom (Ideal.Quotient.mk _ (X i))) = Sum.elim x c :=
    funext fun i ↦ aeval_X _ i
  have e2 : (fun i ↦ h'.hom (Ideal.Quotient.mk _ (X i))) = y := funext fun i ↦ aeval_X _ i
  refine iso.trans (locIso_of_points δ δ' F G (fun A _ _ x hx ↦ hF A x (sol_withFree.mp hx))
    (fun A _ _ y hy u ↦ ?_) (fun A B _ _ _ _ φ x _ ↦ nF A B φ x) (fun A B _ _ _ _ φ y _ ↦ nG A B φ y)
    _ _ ?_ ?_)
  · obtain ⟨a, b⟩ := hG A y hy u
    exact ⟨sol_withFree.mpr a, b⟩
  · rw [e1]; exact hδ.isUnit
  · rw [e1, e2, hxy]

/-- A natural map defined where `δ` is a unit is given by fractions: where it is defined, the
condition that `δ'` is a unit at its value is again that one polynomial is a unit. -/
theorem exists_pullback {σ τ : Type} (δ : MvPolynomial σ ℚ) (δ' : MvPolynomial τ ℚ)
    (F : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (σ → A) → τ → A)
    (nF : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (x : σ → A), IsUnit (aeval x δ) → F B (φ ∘ x) = φ ∘ F A x) :
    ∃ d : MvPolynomial σ ℚ, ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A),
      IsUnit (aeval x d) ↔ IsUnit (aeval x δ) ∧ IsUnit (aeval (F A x) δ') := by
  let S := Localization.Away δ
  let ι : MvPolynomial σ ℚ →ₐ[ℚ] S := IsScalarTower.toAlgHom ℚ _ _
  let u : σ → S := fun i ↦ ι (X i)
  have hu : ∀ p, aeval u p = ι p := fun p ↦ by
    have : aeval u = ι := by ext i; simp [u]
    rw [this]
  have uu : IsUnit (aeval u δ) := by
    rw [hu]; exact IsLocalization.Away.algebraMap_isUnit δ
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj δ (aeval (F S u) δ')
  refine ⟨δ * a, fun A _ _ x ↦ ?_⟩
  rw [map_mul, IsUnit.mul_iff]
  refine and_congr_right fun hx ↦ ?_
  let φ : S →ₐ[ℚ] A := IsLocalization.liftAlgHom (M := Submonoid.powers δ) (f := aeval x) (by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow]
    exact hx.pow n)
  have φι : ∀ p, φ (ι p) = aeval x p := fun p ↦ by simp [φ, ι]
  have φu : φ ∘ u = x := by ext i; simp [u, φι]
  have h1 : φ (aeval (F S u) δ') = aeval (F A x) δ' := by
    have h2 := nF S A φ u uu
    rw [φu] at h2
    rw [h2]
    have : φ.comp (aeval (F S u)) = aeval (R := ℚ) (φ ∘ F S u) := by ext i; simp
    exact congrArg (fun q : MvPolynomial τ ℚ →ₐ[ℚ] A ↦ q δ') this
  have h3 : aeval (F A x) δ' * aeval x δ ^ k = aeval x a := by
    rw [← h1, ← φι δ, ← φι a, ← map_pow, ← map_mul]
    exact congrArg φ ha
  rw [← h3, IsUnit.mul_iff, and_iff_left (hx.pow k)]

/-- The convenient form of the criterion. The maps `F`, `G` are natural where `δ`, `δ'` are
units, and may involve divisions. They need to be inverse only where both are defined. -/
theorem locIso_of_maps {σ τ ρ : Type} [Fintype ρ]
    {E : Set (MvPolynomial σ ℚ)} {E' : Set (MvPolynomial τ ℚ)}
    (δ : MvPolynomial (σ ⊕ ρ) ℚ) (δ' : MvPolynomial τ ℚ)
    (F : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (σ ⊕ ρ → A) → τ → A)
    (G : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (τ → A) → σ ⊕ ρ → A)
    (hF : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ ⊕ ρ → A), Sol E A (x ∘ Sum.inl) →
      IsUnit (aeval x δ) → IsUnit (aeval (F A x) δ') → Sol E' A (F A x) ∧ G A (F A x) = x)
    (hG : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : τ → A), Sol E' A y → IsUnit (aeval y δ') →
      IsUnit (aeval (G A y) δ) → Sol E A (G A y ∘ Sum.inl) ∧ F A (G A y) = y)
    (nF : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (x : σ ⊕ ρ → A), IsUnit (aeval x δ) → F B (φ ∘ x) = φ ∘ F A x)
    (nG : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
      (y : τ → A), IsUnit (aeval y δ') → G B (φ ∘ y) = φ ∘ G A y)
    {x : σ → ℚ} {y : τ → ℚ} (h : Sol E ℚ x) (h' : Sol E' ℚ y) (c : ρ → ℚ)
    (hδ : aeval (Sum.elim x c) δ ≠ 0) (hδ' : aeval y δ' ≠ 0) (hxy : F ℚ (Sum.elim x c) = y) :
    LocIso (zeroSec h.hom (Fintype.card ρ)) h'.hom := by
  obtain ⟨d, hd⟩ := exists_pullback δ δ' F nF
  obtain ⟨d', hd'⟩ := exists_pullback δ' δ G nG
  refine locIso_of_points_free d d' F G (fun A _ _ x hx u ↦ ?_) (fun A _ _ y hy u ↦ ?_)
    (fun A B _ _ _ _ φ x u ↦ nF A B φ x ((hd A x).mp u).1)
    (fun A B _ _ _ _ φ y u ↦ nG A B φ y ((hd' A y).mp u).1) h h' c ?_ hxy
  · obtain ⟨u1, u2⟩ := (hd A x).mp u
    obtain ⟨a, b⟩ := hF A x hx u1 u2
    exact ⟨a, (hd' A _).mpr ⟨u2, by rwa [b]⟩, b⟩
  · obtain ⟨u1, u2⟩ := (hd' A y).mp u
    obtain ⟨a, b⟩ := hG A y hy u1 u2
    exact ⟨a, (hd A _).mpr ⟨u2, by rwa [b]⟩, b⟩
  · rw [← isUnit_iff_ne_zero, hd, hxy]
    exact ⟨hδ.isUnit, hδ'.isUnit⟩

end Threshold
