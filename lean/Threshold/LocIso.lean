import Threshold.Basic

/-! `LocIso` is an equivalence relation and is insensitive to shrinking. -/

namespace Threshold

/-- A common basic open `T` of `A` and `B`, with its point. -/
structure Common {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (a : A →ₐ[ℚ] ℚ) (b : B →ₐ[ℚ] ℚ) where
  T : Type
  [ring : CommRing T]
  [alg : Algebra ℚ T]
  α : A →ₐ[ℚ] T
  β : B →ₐ[ℚ] T
  g : A
  f : B
  hα : @IsLocalization.Away A _ g T _ α.toRingHom.toAlgebra
  hβ : @IsLocalization.Away B _ f T _ β.toRingHom.toAlgebra
  q : T →ₐ[ℚ] ℚ
  ha : ∀ x, q (α x) = a x
  hb : ∀ y, q (β y) = b y

attribute [instance] Common.ring Common.alg

section
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra ℚ A] [Algebra ℚ B]
  [Algebra ℚ C] {a : A →ₐ[ℚ] ℚ} {b : B →ₐ[ℚ] ℚ} {c : C →ₐ[ℚ] ℚ}

/-- Being a localization, along a homomorphism. -/
def IsAway {T : Type} [CommRing T] [Algebra ℚ T] (α : A →ₐ[ℚ] T) (g : A) : Prop :=
  @IsLocalization.Away A _ g T _ α.toRingHom.toAlgebra

theorem isAway_localization (g : A) :
    IsAway (IsScalarTower.toAlgHom ℚ A (Localization.Away g)) g := by
  have : (IsScalarTower.toAlgHom ℚ A (Localization.Away g)).toRingHom.toAlgebra =
      (inferInstance : Algebra A (Localization.Away g)) := by
    apply Algebra.algebra_ext; intro r; rfl
  unfold IsAway; rw [this]; infer_instance

theorem IsAway.equiv {T T' : Type} [CommRing T] [Algebra ℚ T] [CommRing T'] [Algebra ℚ T']
    {α : A →ₐ[ℚ] T} {g : A} (h : IsAway α g) (e : T ≃ₐ[ℚ] T') :
    IsAway ((e : T →ₐ[ℚ] T').comp α) g := by
  let _ := α.toRingHom.toAlgebra
  let _ := ((e : T →ₐ[ℚ] T').comp α).toRingHom.toAlgebra
  have : IsLocalization.Away g T := h
  let e' : T ≃ₐ[A] T' := { e.toRingEquiv with commutes' := fun _ ↦ rfl }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers g) e'

theorem IsAway.exists_equiv {T T' : Type} [CommRing T] [Algebra ℚ T] [CommRing T'] [Algebra ℚ T']
    {α : A →ₐ[ℚ] T} {α' : A →ₐ[ℚ] T'} {g : A} (h : IsAway α g) (h' : IsAway α' g) :
    ∃ e : T ≃ₐ[ℚ] T', ∀ x, e (α x) = α' x := by
  let _ := α.toRingHom.toAlgebra
  let _ := α'.toRingHom.toAlgebra
  have : IsLocalization.Away g T := h
  have : IsLocalization.Away g T' := h'
  let e := IsLocalization.algEquiv (Submonoid.powers g) T T'
  refine ⟨{ e.toRingEquiv with commutes' := fun r ↦ ?_ }, fun x ↦ e.commutes x⟩
  have := e.commutes (algebraMap ℚ A r)
  change e (α _) = α' _ at this
  rwa [α.commutes, α'.commutes] at this

theorem IsAway.comp {T T' : Type} [CommRing T] [Algebra ℚ T] [CommRing T'] [Algebra ℚ T']
    {α : A →ₐ[ℚ] T} {g : A} {γ : T →ₐ[ℚ] T'} {y : A} (h : IsAway α g) (h' : IsAway γ (α y)) :
    IsAway (γ.comp α) (g * y) := by
  let _ := α.toRingHom.toAlgebra
  let _ := γ.toRingHom.toAlgebra
  let _ := (γ.comp α).toRingHom.toAlgebra
  have : IsScalarTower A T T' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalization.Away g T := h
  have : IsLocalization.Away (algebraMap A T y) T' := h'
  exact IsLocalization.Away.mul' T T' g y

theorem IsAway.comp' {T T' : Type} [CommRing T] [Algebra ℚ T] [CommRing T'] [Algebra ℚ T']
    {α : A →ₐ[ℚ] T} {g : A} {γ : T →ₐ[ℚ] T'} {u : T} (h : IsAway α g) (h' : IsAway γ u) :
    ∃ y, IsAway (γ.comp α) y := by
  have key : ∃ y, Associated u (α y) := by
    let _ := α.toRingHom.toAlgebra
    have : IsLocalization.Away g T := h
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers g) u
    exact ⟨y, ((IsLocalization.Away.algebraMap_isUnit (S := T) g).pow n).unit, by
      rw [IsUnit.unit_spec, ← map_pow]; exact hy⟩
  obtain ⟨y, hy⟩ := key
  refine ⟨g * y, h.comp ?_⟩
  let _ := γ.toRingHom.toAlgebra
  have : IsLocalization.Away u T' := h'
  exact IsLocalization.Away.of_associated hy

theorem LocIso.of_common (h : Common a b) : LocIso a b := by
  obtain ⟨e₁, h₁⟩ := (isAway_localization h.g).exists_equiv (α' := h.α) h.hα
  obtain ⟨e₂, h₂⟩ := (isAway_localization h.f).exists_equiv (α' := h.β) h.hβ
  refine ⟨h.g, h.f, e₁.trans e₂.symm, h.q.comp e₁, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact (congrArg h.q (h₁ x)).trans (h.ha x)
  · change h.q (e₁ (e₁.symm (e₂ _))) = _
    rw [e₁.apply_symm_apply]
    exact (congrArg h.q (h₂ y)).trans (h.hb y)

theorem LocIso.common (h : LocIso a b) : Nonempty (Common a b) := by
  obtain ⟨g, f, e, q, h₁, h₂⟩ := h
  exact ⟨{ T := Localization.Away g
           α := IsScalarTower.toAlgHom ℚ _ _
           β := (e.symm : Localization.Away f →ₐ[ℚ] Localization.Away g).comp
             (IsScalarTower.toAlgHom ℚ B _)
           g := g, f := f
           hα := isAway_localization g
           hβ := (isAway_localization f).equiv e.symm
           q := q, ha := h₁, hb := h₂ }⟩

theorem LocIso.symm (h : LocIso a b) : LocIso b a := by
  obtain ⟨h⟩ := h.common
  exact .of_common { T := h.T, α := h.β, β := h.α, g := h.f, f := h.g, hα := h.hβ, hβ := h.hα,
                     q := h.q, ha := h.hb, hb := h.ha }

/-- Extend a point to a localization at an element where it does not vanish. -/
theorem exists_point {g : A} (hg : a g ≠ 0) :
    ∃ q : Localization.Away g →ₐ[ℚ] ℚ, ∀ x, q (IsScalarTower.toAlgHom ℚ A _ x) = a x :=
  ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := a) (by
    rintro ⟨_, n, rfl⟩
    simpa using (isUnit_iff_ne_zero.mpr hg).pow n), fun x ↦ by simp⟩

theorem LocIso.trans (h : LocIso a b) (h' : LocIso b c) : LocIso a c := by
  obtain ⟨h⟩ := h.common
  obtain ⟨h'⟩ := h'.common
  have n₁ : b h.f ≠ 0 := by
    have : IsUnit (h.β h.f) :=
      @IsLocalization.Away.algebraMap_isUnit _ _ _ _ h.β.toRingHom.toAlgebra h.f h.hβ
    rw [← h.hb]; exact (this.map h.q).ne_zero
  have n₂ : b h'.g ≠ 0 := by
    have : IsUnit (h'.α h'.g) :=
      @IsLocalization.Away.algebraMap_isUnit _ _ _ _ h'.α.toRingHom.toAlgebra h'.g h'.hα
    rw [← h'.ha]; exact (this.map h'.q).ne_zero
  let γ := IsScalarTower.toAlgHom ℚ h.T (Localization.Away (h.β h'.g))
  let γ' := IsScalarTower.toAlgHom ℚ h'.T (Localization.Away (h'.α h.f))
  have l : IsAway γ (h.β h'.g) := isAway_localization _
  have l' : IsAway γ' (h'.α h.f) := isAway_localization _
  have k : IsAway (γ.comp h.β) (h.f * h'.g) := IsAway.comp h.hβ l
  have k' : IsAway (γ'.comp h'.α) (h.f * h'.g) := by
    rw [mul_comm]; exact IsAway.comp h'.hα l'
  obtain ⟨e, he⟩ := k'.exists_equiv k
  obtain ⟨y, hy⟩ := IsAway.comp' h.hα l
  obtain ⟨y', hy'⟩ := IsAway.comp' h'.hβ l'
  obtain ⟨q, hq⟩ := exists_point (a := h.q) (g := h.β h'.g) (by rw [h.hb]; exact n₂)
  have hq' : ∀ t, q (e (γ' t)) = h'.q t := by
    have : (q.comp (e : _ →ₐ[ℚ] _)).comp γ' = h'.q := by
      let _ := h'.α.toRingHom.toAlgebra
      have : IsLocalization.Away h'.g h'.T := h'.hα
      have := IsLocalization.ringHom_ext (Submonoid.powers h'.g)
        (j := ((q.comp (e : _ →ₐ[ℚ] _)).comp γ').toRingHom) (k := h'.q.toRingHom)
        (RingHom.ext fun z ↦ by
          change q (e (γ' (h'.α z))) = h'.q (h'.α z)
          have := he z
          change e (γ' (h'.α z)) = γ (h.β z) at this
          rw [this, h'.ha, ← h.hb]; exact hq _)
      exact AlgHom.ext fun t ↦ congrArg (fun r : h'.T →+* ℚ ↦ r t) this
    exact fun t ↦ congrArg (fun r : h'.T →ₐ[ℚ] ℚ ↦ r t) this
  exact .of_common
    { T := Localization.Away (h.β h'.g)
      α := γ.comp h.α
      β := (e : Localization.Away (h'.α h.f) →ₐ[ℚ] Localization.Away (h.β h'.g)).comp
        (γ'.comp h'.β)
      g := y, f := y', hα := hy, hβ := hy'.equiv e, q := q
      ha := fun x ↦ (hq _).trans (h.ha x)
      hb := fun x ↦ (hq' _).trans (h'.hb x) }

/-- Shrinking to a basic neighborhood of the point changes nothing. -/
theorem LocIso.away {g : A} (q : Localization.Away g →ₐ[ℚ] ℚ)
    (hq : ∀ x, q (algebraMap A _ x) = a x) : LocIso a q := by
  refine .of_common
    { T := Localization.Away g, α := IsScalarTower.toAlgHom ℚ _ _, β := AlgHom.id ℚ _
      g := g, f := 1, hα := isAway_localization g, hβ := ?_, q := q, ha := hq, hb := fun _ ↦ rfl }
  exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id

end

end Threshold
