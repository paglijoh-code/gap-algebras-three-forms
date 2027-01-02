import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Jacobian criterion: a polynomial map of affine space to itself is étale where its Jacobian
determinant is invertible. Proved by infinitesimal lifting. -/

open MvPolynomial

namespace Threshold

variable {k : Type*} [CommRing k] {σ : Type*} [Fintype σ]

/-- First order Taylor formula for an increment with `ε i * ε j = 0`. -/
theorem taylor {B : Type*} [CommRing B] [Algebra k B] (y ε : σ → B) (h : ∀ i j, ε i * ε j = 0)
    (p : MvPolynomial σ k) :
    aeval (fun i ↦ y i + ε i) p = aeval y p + ∑ i, aeval y (pderiv i p) * ε i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    have e : (∑ i, aeval y (pderiv i p) * ε i) * ε j = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, h, mul_zero]
    have s : ∑ i, aeval y (pderiv i (p * X j)) * ε i =
        aeval y p * ε j + (∑ i, aeval y (pderiv i p) * ε i) * y j := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, add_mul,
        Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi.symm]
        · simp
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [map_mul, hp, aeval_X, map_mul, aeval_X, s]
    linear_combination e

variable [DecidableEq σ]

/-- The Jacobian determinant. -/
noncomputable def jac (F : σ → MvPolynomial σ k) : MvPolynomial σ k :=
  Matrix.det (Matrix.of fun i j ↦ pderiv j (F i))

theorem eq_zero_of_jac {B : Type*} [CommRing B] [Algebra k B] (F : σ → MvPolynomial σ k)
    (y ε : σ → B) (hu : IsUnit (aeval y (jac F)))
    (h : ∀ i, ∑ j, aeval y (pderiv j (F i)) * ε j = 0) : ε = 0 := by
  have hd : aeval y (jac F) = Matrix.det (Matrix.of fun i j ↦ aeval y (pderiv j (F i))) := by
    rw [jac, AlgHom.map_det]; rfl
  rw [hd] at hu
  have : (Matrix.of fun i j ↦ aeval y (pderiv j (F i))).mulVec ε = 0 := by
    ext i; exact h i
  calc ε = ((Matrix.of fun i j ↦ aeval y (pderiv j (F i)))⁻¹ *
        (Matrix.of fun i j ↦ aeval y (pderiv j (F i)))).mulVec ε := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero]

/-- Étaleness where the Jacobian is invertible, after imposing equations on the target: `π` is the
quotient by the equations and `j` is universal for inverting `δ` and killing their pullbacks. -/
theorem etale_aux {k : Type} [CommRing k] [IsNoetherianRing k] {σ : Type} [Fintype σ]
    [DecidableEq σ] (F : σ → MvPolynomial σ k) (δ : MvPolynomial σ k) (hδ : jac F ∣ δ)
    {A S : Type} [CommRing A] [CommRing S] (π : MvPolynomial σ k →+* A)
    (hπ : Function.Surjective π) (j : MvPolynomial σ k →+* S) (φ : A →+* S)
    (hφ : ∀ p, φ (π p) = j (aeval F p)) (hj : IsUnit (j δ))
    (hl : ∀ {B : Type} [CommRing B] (g : MvPolynomial σ k →+* B) (c : A →+* B), IsUnit (g δ) →
      (∀ p, g (aeval F p) = c (π p)) → ∃ g' : S →+* B, ∀ p, g' (j p) = g p)
    (he : ∀ {B : Type} [CommRing B] (g g' : S →+* B), (∀ p, g (j p) = g' (j p)) → g = g')
    (hf : (j.comp C).FiniteType) : φ.Etale := by
  let P := MvPolynomial σ k
  let _ := φ.toAlgebra
  have nA : IsNoetherianRing A := isNoetherianRing_of_surjective P A π hπ
  have hk : ∀ c : k, j (C c) = φ (π (C c)) := fun c ↦ by rw [hφ, aeval_C]; rfl
  have hX : ∀ i, φ (π (X i)) = j (F i) := fun i ↦ by rw [hφ, aeval_X]
  have hJ : ∀ {B : Type} [CommRing B] (g : P →+* B), IsUnit (g δ) → IsUnit (g (jac F)) :=
    fun g h ↦ isUnit_of_dvd_unit (map_dvd g hδ) h
  have ft : φ.FiniteType := by
    have h2 : j.comp (C : k →+* P) = φ.comp (π.comp (C : k →+* P)) := by
      ext c; exact hk c
    rw [h2] at hf
    exact RingHom.FiniteType.of_comp_finiteType hf
  have fp : Algebra.FinitePresentation A S := Algebra.FinitePresentation.of_finiteType.mp ft
  have fe : Algebra.FormallyEtale A S := by
    refine Algebra.FormallyEtale.iff_comp_bijective.mpr fun B _ _ I hI ↦ ?_
    let _ : Algebra k B := (((algebraMap A B).comp π).comp (C : k →+* P)).toAlgebra
    have hkB : ∀ c : k, algebraMap k B c = algebraMap A B (π (C c)) := fun _ ↦ rfl
    have sq : ∀ a ∈ I, ∀ b ∈ I, a * b = 0 := fun a ha b hb ↦ by
      have := Ideal.mul_mem_mul ha hb
      rwa [← pow_two, hI, Ideal.mem_bot] at this
    -- an algebra map out of `S` is evaluation at the images of the variables
    have ev : ∀ (f : S →ₐ[A] B) (p : P),
        f (j p) = aeval (fun i ↦ f (j (X i))) p := by
      intro f p
      induction p using MvPolynomial.induction_on with
      | C a => rw [hk, aeval_C, hkB]; exact f.commutes (π (C a))
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, hp, aeval_X]
    have evF : ∀ (f : S →ₐ[A] B) i,
        aeval (fun i ↦ f (j (X i))) (F i) = algebraMap A B (π (X i)) := by
      intro f i
      rw [← ev, ← hX]; exact f.commutes (π (X i))
    constructor
    · intro f g hfg
      have hm : ∀ s, g s - f s ∈ I := fun s ↦ by
        have := congrArg (fun q : S →ₐ[A] B ⧸ I ↦ q s) hfg
        exact (Ideal.Quotient.eq.mp this.symm)
      set y := fun i ↦ f (j (X i)) with hy
      set ε := fun i ↦ g (j (X i)) - f (j (X i)) with hε
      have hg : (fun i ↦ g (j (X i))) = fun i ↦ y i + ε i := by
        ext i; simp [hy, hε]
      have hz : ε = 0 := by
        refine eq_zero_of_jac F y ε ?_ fun i ↦ ?_
        · rw [← ev]
          exact (hJ j hj).map f
        · have h1 := taylor y ε (fun i j ↦ sq _ (hm _) _ (hm _)) (F i)
          rw [← hg, evF g, evF f] at h1
          exact left_eq_add.mp h1
      have hx : ∀ p, f (j p) = g (j p) := fun p ↦ by
        rw [ev f, ev g, hg, hz]; simp [hy]
      have : f.toRingHom = g.toRingHom := he _ _ hx
      exact AlgHom.ext fun s ↦ congrArg (fun q : S →+* B ↦ q s) this
    · intro f
      choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (I := I) (f (j (X i)))
      have hev : ∀ p : P, Ideal.Quotient.mk I (aeval y p) = f (j p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => rw [hk, aeval_C, hkB]; exact (f.commutes (π (C a))).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, aeval_X, hy]
      have nil : ∀ a ∈ I, IsNilpotent a := fun a ha ↦ ⟨2, by rw [pow_two]; exact sq a ha a ha⟩
      have lift_unit : ∀ b : B, IsUnit (Ideal.Quotient.mk I b) → IsUnit b := by
        intro b hb
        obtain ⟨c, hc⟩ := hb.exists_right_inv
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        have : b * c - 1 ∈ I := by
          rw [← Ideal.Quotient.eq]; simpa using hc
        have hu : IsUnit (b * c) := by
          simpa using (nil _ this).isUnit_add_one
        exact isUnit_of_mul_isUnit_left hu
      have hu : IsUnit (aeval y (jac F)) := by
        refine lift_unit _ ?_
        rw [hev]
        exact (hJ j hj).map f
      have hd : aeval y (jac F) = Matrix.det (Matrix.of fun i j ↦ aeval y (pderiv j (F i))) := by
        rw [jac, AlgHom.map_det]; rfl
      set D := Matrix.of fun i j ↦ aeval y (pderiv j (F i)) with hD
      set c : σ → B := fun i ↦ algebraMap A B (π (X i)) - aeval y (F i) with hc
      have hcI : ∀ i, c i ∈ I := by
        intro i
        rw [hc, ← Ideal.Quotient.eq, hev, ← hX]
        exact (f.commutes (π (X i))).symm
      set ε := D⁻¹.mulVec c with hε
      have hεI : ∀ i, ε i ∈ I := fun i ↦ by
        rw [hε]; exact I.sum_mem fun j _ ↦ I.mul_mem_left _ (hcI j)
      have hDε : D.mulVec ε = c := by
        rw [hε, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hd ▸ hu), Matrix.one_mulVec]
      set y' := fun i ↦ y i + ε i with hy'
      have hF : ∀ i, aeval y' (F i) = algebraMap A B (π (X i)) := fun i ↦ by
        rw [hy', taylor y ε (fun i j ↦ sq _ (hεI _) _ (hεI _))]
        have := congrFun hDε i
        change ∑ j, aeval y (pderiv j (F i)) * ε j = _ at this
        rw [this, hc]; ring
      have hy'' : ∀ i, Ideal.Quotient.mk I (y' i) = f (j (X i)) := fun i ↦ by
        rw [hy', map_add, hy, Ideal.Quotient.eq_zero_iff_mem.mpr (hεI i), add_zero]
      have hev' : ∀ p : P, Ideal.Quotient.mk I (aeval y' p) = f (j p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => rw [hk, aeval_C, hkB]; exact (f.commutes (π (C a))).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, aeval_X, hy'']
      have hu' : IsUnit ((aeval y' : P →ₐ[k] B).toRingHom δ) := by
        refine lift_unit _ ?_
        change IsUnit (Ideal.Quotient.mk I (aeval y' δ))
        rw [hev']
        exact hj.map f
      have hc' : ∀ p, (aeval y' : P →ₐ[k] B).toRingHom (aeval F p) = algebraMap A B (π p) := by
        intro p
        change aeval y' (aeval F p) = _
        induction p using MvPolynomial.induction_on with
        | C a => rw [aeval_C, ← hkB, MvPolynomial.algebraMap_eq, aeval_C]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, aeval_X, hF]
      obtain ⟨g₀, g₀e⟩ := hl _ (algebraMap A B) hu' hc'
      replace g₀e : ∀ p, g₀ (j p) = aeval y' p := g₀e
      have hcomp : ∀ a, g₀ (φ a) = algebraMap A B a := by
        intro a
        obtain ⟨p, rfl⟩ := hπ a
        rw [hφ, g₀e]; exact hc' p
      let g : S →ₐ[A] B := { g₀ with commutes' := hcomp }
      refine ⟨g, AlgHom.ext fun s ↦ ?_⟩
      have : (Ideal.Quotient.mk I).comp g₀ = f.toRingHom :=
        he _ _ fun p ↦ by
          change Ideal.Quotient.mk I (g₀ (j p)) = f (j p)
          rw [g₀e, hev']
      exact congrArg (fun q : S →+* B ⧸ I ↦ q s) this
  exact ⟨fe, fp⟩

end Threshold
