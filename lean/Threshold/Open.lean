import Threshold.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! The last step of the transfer theorem: an étale morphism that is injective on
field-valued points is an open immersion, and for rings this gives `LocIso`.
Nilpotents are allowed. -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Threshold

theorem isOpenImmersion_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f]
    (h : ∀ (K : Type u) [Field K], Function.Injective (fun g : Spec (.of K) ⟶ X ↦ g ≫ f)) :
    IsOpenImmersion f := by
  have hs : Surjective (pullback.diagonal f) := ((tfae_universallyInjective f).out 2 4).mp h
  have hi : IsIso (pullback.diagonal f) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]
    exact ⟨inferInstance, hs⟩
  have : Mono f := (pullback.isIso_diagonal_iff f).mp hi
  exact IsOpenImmersion.of_flat_of_mono f

/-- Injective on points with values in fields. -/
def PointInj {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  ∀ (K : Type u) [Field K] (f g : B →+* K), f.comp φ = g.comp φ → f = g

theorem spec_isOpenImmersion {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (he : φ.Etale) (hi : PointInj φ) : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by
  have : Etale (Spec.map (CommRingCat.ofHom φ)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]; exact he
  refine isOpenImmersion_of_etale _ fun K _ f g h ↦ ?_
  obtain ⟨f, rfl⟩ := Spec.map_surjective f
  obtain ⟨g, rfl⟩ := Spec.map_surjective g
  simp only [← Spec.map_comp] at h
  have h' := Spec.map_injective h
  congr 1
  ext1
  exact hi K _ _ (congrArg CommRingCat.Hom.hom h')

theorem bijective_of_etale {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (he : φ.Etale) (hi : PointInj φ) (hs : Function.Surjective (PrimeSpectrum.comap φ)) :
    Function.Bijective φ := by
  have h1 := spec_isOpenImmersion φ he hi
  have h2 : Surjective (Spec.map (CommRingCat.ofHom φ)) := ⟨hs⟩
  have h3 : IsIso (Spec.map (CommRingCat.ofHom φ)) := by
    rw [isIso_iff_isOpenImmersion_and_surjective]; exact ⟨h1, h2⟩
  have h3' : IsIso (Scheme.Spec.map (CommRingCat.ofHom φ).op) := h3
  have h4 : IsIso (CommRingCat.ofHom φ) :=
    (isIso_op_iff (CommRingCat.ofHom φ)).mp
      (isIso_of_reflects_iso (CommRingCat.ofHom φ).op Scheme.Spec)
  exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom φ)

/-- The bridge: an étale map of `ℚ`-algebras that is injective on field-valued points is a
pointed local isomorphism at every rational point of its source. -/
theorem locIso_of_etale {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (he : φ.toRingHom.Etale) (hi : PointInj φ.toRingHom) (b : B →ₐ[ℚ] ℚ) :
    LocIso b (b.comp φ) := by
  have ho := spec_isOpenImmersion _ he hi
  let x : PrimeSpectrum B := ⟨RingHom.ker b, RingHom.ker_isPrime _⟩
  have hop : IsOpen (Set.range (PrimeSpectrum.comap φ.toRingHom)) :=
    ho.base_open.isOpen_range
  obtain ⟨_, ⟨f, rfl⟩, hxf, hf⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (Set.mem_range_self x) hop
  have hbf : b (φ f) ≠ 0 := fun h ↦ hxf h
  let ψ : Localization.Away f →ₐ[ℚ] Localization.Away (φ f) :=
    IsLocalization.Away.mapₐ (Localization.Away f) (Localization.Away (φ f)) φ f
  have hψ : ∀ a, ψ (algebraMap A _ a) = algebraMap B _ (φ a) := fun a ↦ by
    simp [ψ, IsLocalization.Away.mapₐ, IsLocalization.Away.map]
  have bij : Function.Bijective ψ.toRingHom := by
    refine bijective_of_etale _ ?_ ?_ ?_
    · exact RingHom.Etale.propertyIsLocal.localizationAwayPreserves φ.toRingHom f _ _ he
    · intro K _ g g' h
      refine IsLocalization.ringHom_ext (Submonoid.powers (φ f)) (hi K _ _ ?_)
      ext a
      have := congrArg (fun q : Localization.Away f →+* K ↦ q (algebraMap A _ a)) h
      change g (ψ _) = g' (ψ _) at this
      rw [hψ] at this; exact this
    · intro p
      have hp : p.comap (algebraMap A (Localization.Away f)) ∈
          (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) := by
        rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
        exact Set.mem_range_self p
      obtain ⟨q, hq⟩ := hf hp
      have hq' : q ∈ Set.range (PrimeSpectrum.comap
          (algebraMap B (Localization.Away (φ f)))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (φ f)) (φ f)]
        rw [← hq] at hp; exact hp
      obtain ⟨q', rfl⟩ := hq'
      refine ⟨q', PrimeSpectrum.localization_comap_injective (Localization.Away f)
        (Submonoid.powers f) ?_⟩
      rw [← hq, ← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply]
      congr 1
      ext a; exact hψ a
  let e := AlgEquiv.ofBijective ψ bij
  let q : Localization.Away (φ f) →ₐ[ℚ] ℚ :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (φ f)) (f := b) (by
      rintro ⟨_, n, rfl⟩
      simpa using (isUnit_iff_ne_zero.mpr hbf).pow n)
  have hq : ∀ y, q (algebraMap B _ y) = b y := fun y ↦ by simp [q]
  refine ⟨φ f, f, e.symm, q, hq, fun y ↦ ?_⟩
  change q (ψ (algebraMap A _ y)) = b (φ y)
  rw [hψ, hq]

end Threshold
