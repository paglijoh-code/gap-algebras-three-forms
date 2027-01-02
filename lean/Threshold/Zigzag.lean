import Threshold.Statement
import Threshold.Tame

/-! Tameness of the local ring at the mark is invariant under smooth equivalence. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped DualNumber

namespace Threshold

/-- The ground field in the local ring at the mark. -/
noncomputable def Pointed.str {K : Type} [Field K] (P : Pointed K) :
    K →+* P.X.left.presheaf.stalk P.pt :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ P.X.hom.appTop ≫
    P.X.left.presheaf.germ ⊤ P.pt (Opens.mem_top _)).hom

/-- Every tangent vector at the mark, or at a generization, kills the nilpotent germs. -/
def Pointed.Tame {K : Type} [Field K] (P : Pointed K) : Prop := Threshold.Tame P.str

/-- Nilpotent germs on the source of a smooth map come from the target. -/
theorem nilradical_stalk_le {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (x : X) :
    nilradical (X.presheaf.stalk x) ≤
      (nilradical (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom := by
  intro s hs
  obtain ⟨k, hk⟩ := mem_nilradical.mp hs
  obtain ⟨U, hxU, t, rfl⟩ := X.presheaf.exists_germ_eq s
  have h0 : X.presheaf.germ U x hxU (t ^ k) = X.presheaf.germ U x hxU 0 := by
    rw [map_pow, map_zero]; exact hk
  obtain ⟨W, hxW, i, j, h1⟩ := X.presheaf.germ_eq x hxU hxU _ _ h0
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hxU₀, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (W ⊓ f ⁻¹ᵁ U₀ : X.Opens) from ⟨hxW, hxU₀⟩) (W ⊓ f ⁻¹ᵁ U₀ : X.Opens).2
  have hVW' : V ≤ W := fun y hy ↦ (hVW hy).1
  have hVU₀ : V ≤ f ⁻¹ᵁ U₀ := fun y hy ↦ (hVW hy).2
  have hnil : X.presheaf.map (homOfLE hVW' ≫ i).op t ∈ nilradical Γ(X, V) := by
    refine mem_nilradical.mpr ⟨k, ?_⟩
    have := congrArg (X.presheaf.map (homOfLE hVW').op) h1
    rw [map_zero, map_zero, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      map_pow] at this
    exact this
  have hsm := f.smooth_appLE hU₀ hV hVU₀
  have hle : nilradical Γ(X, V) ≤ (nilradical Γ(Y, U₀)).map (f.appLE U₀ V hVU₀).hom := by
    algebraize [(f.appLE U₀ V hVU₀).hom]
    exact nilradical_le_of_smooth
  have hcomp : f.appLE U₀ V hVU₀ ≫ X.presheaf.germ V x hxV =
      Y.presheaf.germ U₀ (f x) hxU₀ ≫ f.stalkMap x := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res]
  have hmap : (nilradical Γ(Y, U₀)).map (f.appLE U₀ V hVU₀).hom ≤
      ((nilradical (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom).comap
        (X.presheaf.germ V x hxV).hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have e : X.presheaf.germ V x hxV (f.appLE U₀ V hVU₀ a) =
        f.stalkMap x (Y.presheaf.germ U₀ (f x) hxU₀ a) := congr($hcomp a)
    rw [Ideal.mem_comap, Ideal.mem_comap]
    refine (congrArg (· ∈ (nilradical (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) e).mpr ?_
    exact Ideal.mem_map_of_mem _ (mem_nilradical.mpr ((mem_nilradical.mp ha).map
      (Y.presheaf.germ U₀ (f x) hxU₀).hom))
  have := Ideal.mem_comap.mp (hmap (hle hnil))
  have e : X.presheaf.germ V x hxV (X.presheaf.map (homOfLE hVW' ≫ i).op t) =
      X.presheaf.germ U x hxU t := X.presheaf.germ_res_apply _ _ _ _
  exact (congrArg (· ∈ (nilradical (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom) e).mp this

theorem Pointed.tame_iff_image {K : Type} [Field K] (P : Pointed K) (Y : Over (Spec (.of K)))
    (hY₁ : LocallyOfFiniteType Y.hom) (hY₂ : QuasiCompact Y.hom) (f : P.X ⟶ Y)
    (hf : Smooth f.left) : P.Tame ↔ Pointed.Tame ⟨Y, hY₁, hY₂, f.left P.pt⟩ := by
  let g := (f.left.stalkMap P.pt).hom
  have hs : P.str = g.comp (Pointed.str ⟨Y, hY₁, hY₂, f.left P.pt⟩) := by
    have e : P.X.hom.appTop ≫ P.X.left.presheaf.germ ⊤ P.pt (Opens.mem_top _) =
        (Y.hom.appTop ≫ Y.left.presheaf.germ ⊤ (f.left P.pt) (Opens.mem_top _)) ≫
          f.left.stalkMap P.pt := by
      rw [Category.assoc, Scheme.Hom.germ_stalkMap, ← Over.w f, Scheme.Hom.comp_appTop,
        Category.assoc]
      rfl
    have := congrArg (fun q ↦ ((Scheme.ΓSpecIso (.of K)).inv ≫ q).hom) e
    exact this
  have h₁ : g.FormallySmooth := by
    have : P.pt ∈ f.left.smoothLocus := by rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    exact Scheme.Hom.mem_smoothLocus.mp this
  have h₂ : g.Flat := Flat.stalkMap f.left P.pt
  have h₃ : IsLocalHom g := inferInstanceAs (IsLocalHom (f.left.stalkMap P.pt).hom)
  have h₄ := nilradical_stalk_le f.left P.pt
  let _ := g.toAlgebra
  have : Algebra.FormallySmooth (Y.left.presheaf.stalk (f.left P.pt))
      (P.X.left.presheaf.stalk P.pt) := h₁
  have : Module.Flat (Y.left.presheaf.stalk (f.left P.pt)) (P.X.left.presheaf.stalk P.pt) := h₂
  have : Module.FaithfullyFlat (Y.left.presheaf.stalk (f.left P.pt))
      (P.X.left.presheaf.stalk P.pt) := 
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ _ h₃
  unfold Pointed.Tame
  rw [hs]
  exact ⟨fun h ↦ Tame.down h, fun h ↦ Tame.up h h₄⟩

theorem Pointed.tame_iff_of_hom {K : Type} [Field K] {P Q : Pointed K} (f : P.X ⟶ Q.X)
    (hf : Smooth f.left) (h : f.left P.pt = Q.pt) : P.Tame ↔ Q.Tame := by
  have := P.tame_iff_image Q.X Q.ft Q.qc f hf
  rwa [h] at this

/-- Tameness is an invariant of smooth equivalence. -/
theorem Pointed.tame_iff {K : Type} [Field K] {P Q : Pointed K} (h : SmoothEquiv P Q) :
    P.Tame ↔ Q.Tame := by
  induction h with
  | rel P Q h => obtain ⟨f, hf, e⟩ := h; exact Pointed.tame_iff_of_hom f hf e
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

section
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  (x : PrimeSpectrum A)

theorem Pointed.str_spec : (Pointed.spec (K := K) A x).str =
    (algebraMap A ((Spec.structureSheaf A).presheaf.stalk x)).comp (algebraMap K A) := by
  rw [Pointed.str]
  change ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap K A))).appTop ≫
    (Spec (.of A)).presheaf.germ ⊤ x (Opens.mem_top _)).hom = _
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

/-- A tame algebra is tame at every prime. -/
theorem Pointed.tame_spec (h : Threshold.Tame (algebraMap K A)) :
    (Pointed.spec (K := K) A x).Tame := by
  have := h.localization (B := (Spec.structureSheaf A).presheaf.stalk x) x.asIdeal.primeCompl
  rw [← Pointed.str_spec] at this
  exact this

/-- At a tame point the tangent vectors kill the nilpotents. -/
theorem Pointed.Tame.eq_zero (h : (Pointed.spec (K := K) A x).Tame) {L : Type} [Field L]
    (φ : A →+* L[ε]) (hφ : ∀ c, (φ (algebraMap K A c)).snd = 0)
    (hx : ∀ a ∉ x.asIdeal, (φ a).fst ≠ 0) {n : A} (hn : IsNilpotent n) : φ n = 0 := by
  have hu : ∀ a : x.asIdeal.primeCompl, IsUnit (φ a) := fun a ↦
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (hx a a.2))
  have h' : Threshold.Tame ((algebraMap A ((Spec.structureSheaf A).presheaf.stalk x)).comp
      (algebraMap K A)) := by rw [← Pointed.str_spec]; exact h
  have := h' L (IsLocalization.lift (M := x.asIdeal.primeCompl) hu)
    (fun c ↦ by rw [RingHom.comp_apply, IsLocalization.lift_eq]; exact hφ c)
    (algebraMap _ _ n) (hn.map _)
  rwa [IsLocalization.lift_eq] at this
end

end Threshold
