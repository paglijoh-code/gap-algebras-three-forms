import Threshold.Main
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.RingHom.Smooth

/-! Open realization over `ℚ` gives smooth realization over `ℂ`. This is (ii) ⇒ (iii) of
Theorem 1.1. -/

open MvPolynomial AlgebraicGeometry CategoryTheory TensorProduct

namespace Threshold

/-! ### Smooth maps of affine schemes -/

/-- A smooth map of algebras is one step of a zigzag. -/
theorem SmoothEquiv.of_algHom {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B] (f : A →ₐ[K] B)
    (hf : f.toRingHom.Smooth) (y : PrimeSpectrum B) :
    SmoothEquiv (Pointed.spec (K := K) B y)
      (Pointed.spec (K := K) A (PrimeSpectrum.comap f.toRingHom y)) := by
  refine .rel _ _ ⟨Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) ?_, ?_, rfl⟩
  · change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact f.comp_algebraMap
  · change Smooth (Spec.map (CommRingCat.ofHom f.toRingHom))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact hf

section
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Smoothness survives extension of scalars. -/
theorem smooth_lTensor {R A B D : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing D]
    [Algebra R A] [Algebra R B] [Algebra R D] {f : B →ₐ[R] D} (hf : f.toRingHom.Smooth) :
    (Algebra.TensorProduct.lTensor (S := A) A f).toRingHom.Smooth := by
  algebraize [f.toRingHom, (Algebra.TensorProduct.lTensor (S := A) A f).toRingHom]
  let e : A ⊗[R] D ≃ₐ[A ⊗[R] B] (A ⊗[R] B) ⊗[B] D :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm,
      commutes' x := congr($(Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor R B D A) x) }
  exact Algebra.Smooth.of_equiv e.symm
end

/-! ### Extension of scalars of a system -/

/-- Equations over `ℚ`, read over `ℂ`. -/
noncomputable def baseEquiv {σ : Type} (J : Ideal (MvPolynomial σ ℚ)) (J' : Ideal (MvPolynomial σ ℂ))
    (h : J' = J.map (MvPolynomial.map (algebraMap ℚ ℂ))) :
    (MvPolynomial σ ℂ ⧸ J') ≃ₐ[ℂ] ℂ ⊗[ℚ] (MvPolynomial σ ℚ ⧸ J) :=
  (Ideal.quotientEquivAlg J'
    (J.map (Algebra.TensorProduct.includeRight : MvPolynomial σ ℚ →ₐ[ℚ] ℂ ⊗[ℚ] _))
    (algebraTensorAlgEquiv ℚ ℂ).symm (by
      subst h
      rw [Ideal.map_map]
      refine congrArg (fun q : MvPolynomial σ ℚ →+* _ ↦ J.map q) (RingHom.ext fun x ↦ ?_)
      exact (algebraTensorAlgEquiv_symm_map ℚ ℂ x).symm)).trans
    (Algebra.TensorProduct.tensorQuotientEquiv ℂ (MvPolynomial σ ℚ) ℂ J).symm

theorem baseEquiv_X {σ : Type} (J : Ideal (MvPolynomial σ ℚ)) (J' : Ideal (MvPolynomial σ ℂ))
    (h : J' = J.map (MvPolynomial.map (algebraMap ℚ ℂ))) (i : σ) :
    baseEquiv J J' h (Ideal.Quotient.mk _ (X i)) = 1 ⊗ₜ Ideal.Quotient.mk _ (X i) := by
  rw [baseEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq]
  change Ideal.Quotient.mk _ ((algebraTensorAlgEquiv ℚ ℂ).symm (X i)) = _
  rw [algebraTensorAlgEquiv_symm_X]
  rfl

/-- The law equations over `ℂ` are those over `ℚ`. -/
theorem span_lawEqs (V W Z : Type) [Fintype W] : Ideal.span (lawEqs ℂ V W Z) =
    (Ideal.span (lawEqs ℚ V W Z)).map (MvPolynomial.map (algebraMap ℚ ℂ)) := by
  have hB : ∀ i j w, MvPolynomial.map (algebraMap ℚ ℂ) (genB ℚ V W Z i j w) = genB ℂ V W Z i j w :=
    fun _ _ _ ↦ map_X _ _
  have hC : ∀ i w z, MvPolynomial.map (algebraMap ℚ ℂ) (genC ℚ V W Z i w z) = genC ℂ V W Z i w z :=
    fun _ _ _ ↦ map_X _ _
  have hJ : ∀ u v t z, MvPolynomial.map (algebraMap ℚ ℂ)
      (cyc (genB ℚ V W Z) (genC ℚ V W Z) u v t z) = cyc (genB ℂ V W Z) (genC ℂ V W Z) u v t z :=
    fun _ _ _ _ ↦ by simp only [cyc, map_sum, map_add, map_mul, hB, hC]
  rw [Ideal.map_span]
  congr 1
  ext f
  constructor
  · rintro ((⟨i, w, rfl⟩ | ⟨i, j, w, rfl⟩) | ⟨u, v, t, z, rfl⟩)
    · exact ⟨_, .inl (.inl ⟨i, w, rfl⟩), hB _ _ _⟩
    · exact ⟨_, .inl (.inr ⟨i, j, w, rfl⟩), by rw [map_add, hB, hB]⟩
    · exact ⟨_, .inr ⟨u, v, t, z, rfl⟩, hJ _ _ _ _⟩
  · rintro ⟨_, ((⟨i, w, rfl⟩ | ⟨i, j, w, rfl⟩) | ⟨u, v, t, z, rfl⟩), rfl⟩
    · exact .inl (.inl ⟨i, w, hB _ _ _⟩)
    · exact .inl (.inr ⟨i, j, w, by rw [map_add, hB, hB]⟩)
    · exact .inr ⟨u, v, t, z, hJ _ _ _ _⟩

/-! ### Onto brackets -/

/-- Rational vectors that span keep spanning over a larger field. -/
theorem span_map_top {F κ ι : Type} [Field F] [Finite ι] (j : ℚ →+* F) {v : κ → ι → ℚ}
    (h : Submodule.span ℚ (Set.range v) = ⊤) :
    Submodule.span F (Set.range fun q i ↦ j (v q i)) = ⊤ := by
  classical
  have key : ∀ u : ι → ℚ, (fun i ↦ j (u i)) ∈ Submodule.span F (Set.range fun q i ↦ j (v q i)) := by
    intro u
    have hu : u ∈ Submodule.span ℚ (Set.range v) := by rw [h]; trivial
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨q, rfl⟩ := hx; exact Submodule.subset_span ⟨q, rfl⟩
    | zero => convert Submodule.zero_mem _; simp
    | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy; exact map_add j _ _
    | smul c x _ hx => convert Submodule.smul_mem _ (j c) hx; exact map_mul j _ _
  rw [eq_top_iff, ← (Pi.basisFun F ι).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have e : (fun i' ↦ j ((Pi.single i 1 : ι → ℚ) i')) = Pi.basisFun F ι i := by
    funext i'
    rw [Pi.basisFun_apply, Pi.single_apply, Pi.single_apply, apply_ite j, map_one, map_zero]
  exact e ▸ key (Pi.single i 1)

/-- Ontoness depends only on the values of the brackets, and may be read over `ℚ`. -/
theorem Onto.of_rat {V W Z F : Type} [Fintype W] [Finite Z] [Field F]
    {l : LawRing ℚ V W Z →+* ℚ} (h : Onto l) (j : ℚ →+* F) (φ : LawRing ℂ V W Z →+* F)
    (hB : ∀ u v w, brB φ u v w = j (brB l u v w)) (hC : ∀ u w z, brC φ u w z = j (brC l u w z)) :
    Onto φ := by
  constructor
  · rw [← span_map_top j h.1]
    congr 2; funext q w; exact hB _ _ _
  · rw [← span_map_top j h.2]
    congr 2; funext q z; exact hC _ _ _

/-! ### The theorem -/

/-- A basic open neighborhood is smooth. -/
theorem IsAway.smooth {A T : Type} [CommRing A] [CommRing T] [Algebra ℚ A] [Algebra ℚ T]
    {α : A →ₐ[ℚ] T} {g : A} (h : IsAway α g) : α.toRingHom.Smooth := by
  let _ := α.toRingHom.toAlgebra
  have : IsLocalization.Away g T := h
  exact RingHom.Smooth.holdsForLocalizationAway T g

/-- Free coordinates are smooth. -/
theorem smooth_comp_C {A T : Type} [CommRing A] [CommRing T] [Algebra ℚ A] [Algebra ℚ T] {s : ℕ}
    (α : MvPolynomial (Fin s) A →ₐ[ℚ] T) (hα : α.toRingHom.Smooth) :
    (α.comp (IsScalarTower.toAlgHom ℚ A (MvPolynomial (Fin s) A))).toRingHom.Smooth := by
  have e : (algebraMap A (MvPolynomial (Fin s) A)).Smooth :=
    RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  exact e.comp hα

/-- Theorem 1.1, (ii) ⇒ (iii). -/
theorem OpenRealization.smooth {r : ℕ} (H : OpenRealization r) : SmoothRealization r := by
  intro n I a h
  let p : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℚ := Ideal.Quotient.liftₐ I (aeval a) fun f hf ↦ h f hf
  obtain ⟨d, s, l, hd, hl, hloc⟩ := H n I p
  obtain ⟨c⟩ := hloc.common
  have hβ : c.β.toRingHom.Smooth := IsAway.smooth c.hβ
  have hα : c.α.toRingHom.Smooth := IsAway.smooth c.hα
  have : Algebra.FiniteType ℚ c.T := by
    have h₁ : (algebraMap ℚ (LawRing ℚ (Fin d) (Fin d) (Fin r))).FiniteType :=
      (RingHom.finiteType_algebraMap).mpr inferInstance
    have h₂ := RingHom.FiniteType.comp
      (RingHom.FiniteType.of_finitePresentation hβ.finitePresentation) h₁
    rw [← RingHom.finiteType_algebraMap, ← c.β.comp_algebraMap]
    exact h₂
  let ι : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] MvPolynomial (Fin s) (MvPolynomial (Fin n) ℚ ⧸ I) :=
    IsScalarTower.toAlgHom ℚ _ _
  have hια : (c.α.comp ι).toRingHom.Smooth := smooth_comp_C c.α hα
  let eX := baseEquiv I _ rfl
  let eL := baseEquiv _ _ (span_lawEqs (Fin d) (Fin d) (Fin r))
  let fX := (Algebra.TensorProduct.lTensor (S := ℂ) ℂ (c.α.comp ι)).comp eX.toAlgHom
  let fL := (Algebra.TensorProduct.lTensor (S := ℂ) ℂ c.β).comp eL.toAlgHom
  have iso : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B),
      e.toAlgHom.toRingHom.Smooth := fun e ↦
    RingHom.Smooth.holdsForLocalizationAway.of_bijective _ _ e.bijective
  have hfX : fX.toRingHom.Smooth := (iso eX).comp (smooth_lTensor hια)
  have hfL : fL.toRingHom.Smooth := (iso eL).comp (smooth_lTensor hβ)
  let q : ℂ ⊗[ℚ] c.T →ₐ[ℂ] ℂ := Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ)
    ((Algebra.ofId ℚ ℂ).comp c.q) fun _ _ ↦ Commute.all _ _
  have hq : ∀ t, q (1 ⊗ₜ t) = (c.q t : ℂ) := fun t ↦ by simp [q]
  let y : PrimeSpectrum (ℂ ⊗[ℚ] c.T) := ⟨RingHom.ker q.toRingHom, RingHom.ker_isPrime _⟩
  have hX : PrimeSpectrum.comap fX.toRingHom y =
      ⟨RingHom.ker (complexPoint I a h), RingHom.ker_isPrime _⟩ := by
    have : q.toRingHom.comp fX.toRingHom = complexPoint I a h := by
      refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun x ↦ ?_) fun i ↦ ?_)
      · refine ((q.comp fX).commutes x).trans ?_
        change x = eval _ (C x)
        rw [eval_C]
      · change q ((Algebra.TensorProduct.lTensor (S := ℂ) ℂ (c.α.comp ι))
          (eX (Ideal.Quotient.mk _ (X i)))) = eval (fun i ↦ (a i : ℂ)) (X i)
        rw [baseEquiv_X, eval_X]
        refine (hq _).trans ?_
        change ((c.q (c.α (C (Ideal.Quotient.mk I (X i)))) : ℚ) : ℂ) = _
        have hp : p (Ideal.Quotient.mk I (X i)) = a i := aeval_X _ _
        rw [c.ha]
        simp [zeroSec, hp]
    refine PrimeSpectrum.ext ?_
    change (RingHom.ker q.toRingHom).comap fX.toRingHom = RingHom.ker _
    rw [RingHom.comap_ker, this]
  let x := PrimeSpectrum.comap fL.toRingHom y
  have hL : ∀ i, q (fL (Ideal.Quotient.mk _ (X i))) = (l (Ideal.Quotient.mk _ (X i)) : ℂ) := by
    intro i
    change q ((Algebra.TensorProduct.lTensor (S := ℂ) ℂ c.β) (eL (Ideal.Quotient.mk _ (X i)))) = _
    rw [baseEquiv_X, ← c.hb]
    exact hq _
  let j : ℚ →+* x.asIdeal.ResidueField :=
    (algebraMap (LawRing ℂ (Fin d) (Fin d) (Fin r)) _).comp
      ((algebraMap ℂ (LawRing ℂ (Fin d) (Fin d) (Fin r))).comp (algebraMap ℚ ℂ))
  have val : ∀ i, algebraMap (LawRing ℂ (Fin d) (Fin d) (Fin r)) x.asIdeal.ResidueField
      (Ideal.Quotient.mk _ (X i)) = j (l (Ideal.Quotient.mk _ (X i))) := by
    intro i
    rw [← sub_eq_zero]
    change algebraMap (LawRing ℂ (Fin d) (Fin d) (Fin r)) _ _ -
      algebraMap (LawRing ℂ (Fin d) (Fin d) (Fin r)) x.asIdeal.ResidueField
        (algebraMap ℂ (LawRing ℂ (Fin d) (Fin d) (Fin r)) (algebraMap ℚ ℂ _)) = 0
    rw [← map_sub, Ideal.algebraMap_residueField_eq_zero]
    change q (fL _) = 0
    rw [map_sub, map_sub, hL, AlgHom.commutes, AlgHom.commutes]
    exact sub_self _
  refine ⟨d, d, x, hd, hd, hl.of_rat j _ (fun _ _ _ ↦ val _) (fun _ _ _ ↦ val _), ?_⟩
  rw [← hX]
  exact (SmoothEquiv.of_algHom fX hfX y).symm.trans _ _ _ (SmoothEquiv.of_algHom fL hfL y)

/-- Theorem 1.1, (i) ⇒ (iii). -/
theorem smoothRealization {r : ℕ} (hr : 3 ≤ r) : SmoothRealization r :=
  (openRealization hr).smooth

end Threshold
