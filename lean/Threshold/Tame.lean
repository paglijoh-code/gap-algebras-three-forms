import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Smooth.IntegralClosure

/-! Tame algebras: every tangent vector kills the nilpotent functions. The property passes both
ways along smooth maps. It is the invariant that separates one output from `x ^ 2 = 0`. -/

open scoped DualNumber TensorProduct Polynomial
open TrivSqZeroExt

namespace Threshold

/-- Every tangent vector over `K`, with values in a field, kills the nilpotent elements. -/
def Tame {K A : Type} [CommRing K] [CommRing A] (i : K →+* A) : Prop :=
  ∀ (L : Type) [Field L] (φ : A →+* L[ε]), (∀ c, (φ (i c)).snd = 0) →
    ∀ n, IsNilpotent n → φ n = 0

section
variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra A B] {i : K →+* A}

theorem coeff_one_nilpotent {p : A[X]} (hp : IsIntegral A p) : IsNilpotent (p.coeff 1) := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro P hP
  have : P.IsPrime := hP
  have h : IsIntegral (A ⧸ P) (p.map (Ideal.Quotient.mk P)) := by
    obtain ⟨q, hq, h0⟩ := hp
    refine ⟨q.map (Ideal.Quotient.mk P), hq.map _, ?_⟩
    have := congrArg (Polynomial.mapRingHom (Ideal.Quotient.mk P)) h0
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    ext x; simp
  obtain ⟨q, hq, h0⟩ := h
  by_contra hc
  have hd : (p.map (Ideal.Quotient.mk P)).natDegree ≠ 0 := by
    intro hd
    have := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p.map (Ideal.Quotient.mk P)) (n := 1)
      (by omega)
    rw [Polynomial.coeff_map] at this
    exact hc (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h1 : q.comp (p.map (Ideal.Quotient.mk P)) = 0 := h0
  have h2 := Polynomial.natDegree_comp (p := q) (q := p.map (Ideal.Quotient.mk P))
  rw [h1, Polynomial.natDegree_zero, eq_comm, mul_eq_zero] at h2
  have h3 := h2.resolve_right hd
  rw [hq.natDegree_eq_zero.mp h3] at h1
  simp at h1

/-- The nilpotents of a smooth algebra come from the base. -/
theorem nilradical_le_of_smooth [Algebra.Smooth A B] :
    nilradical B ≤ (nilradical A).map (algebraMap A B) := by
  intro n hn
  -- coefficient of `T`, as a map `B ⊗ A[T] → B`
  let c : B ⊗[A] A[X] →ₗ[B] B :=
    TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.toSpanSingleton B (A[X] →ₗ[A] B)
        ((Algebra.linearMap A B).comp (Polynomial.lcoeff A 1))))
  have hc : ∀ (b : B) (p : A[X]), c (b ⊗ₜ p) = b * algebraMap A B (p.coeff 1) := by
    intro b p; simp [c]
  have hx : IsIntegral B (n ⊗ₜ[A] (Polynomial.X : A[X])) := by
    obtain ⟨k, hk⟩ := mem_nilradical.mp hn
    have : IsNilpotent (n ⊗ₜ[A] (Polynomial.X : A[X])) := ⟨k, by
      rw [Algebra.TensorProduct.tmul_pow, hk, TensorProduct.zero_tmul]⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨Polynomial.X ^ k, Polynomial.monic_X_pow k, by simpa using hk⟩
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A) (S := B)
    (B := A[X])).2 ⟨_, hx⟩
  have key : ∀ y : B ⊗[A] integralClosure A A[X],
      c (TensorProduct.toIntegralClosure A B A[X] y : B ⊗[A] A[X]) ∈
        (nilradical A).map (algebraMap A B) := by
    intro y
    induction y with
    | add x y hx hy =>
      rw [map_add, Subalgebra.coe_add, map_add]; exact add_mem hx hy
    | tmul b p =>
      have : (TensorProduct.toIntegralClosure A B A[X] (b ⊗ₜ p) : B ⊗[A] A[X]) = b ⊗ₜ p.1 := rfl
      rw [this, hc]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (coeff_one_nilpotent p.2))
  have := key y
  rw [hy, hc] at this
  simpa using this

theorem Tame.up (h : Tame i) (hn : nilradical B ≤ (nilradical A).map (algebraMap A B)) :
    Tame ((algebraMap A B).comp i) := by
  intro L _ φ hφ n hnil
  have : (nilradical A).map (algebraMap A B) ≤ RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact h L (φ.comp (algebraMap A B)) hφ a ha
  exact this (hn hnil)

theorem Tame.localization (h : Tame i) (M : Submonoid A) [IsLocalization M B] :
    Tame ((algebraMap A B).comp i) := by
  refine h.up fun n hn ↦ ?_
  obtain ⟨k, hk⟩ := mem_nilradical.mp hn
  obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj M n
  have h0 : algebraMap A B (a ^ k) = algebraMap A B 0 := by
    rw [map_pow, ← ha, mul_pow, hk, zero_mul, map_zero]
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M B).mp h0
  have hca : (c : A) * a ∈ nilradical A := mem_nilradical.mpr ⟨k + 1, by
    rw [mul_pow, pow_succ (c : A), pow_succ a,
      show (c : A) ^ k * c * (a ^ k * a) = c ^ k * (c * a ^ k) * a by ring, hc]; simp⟩
  have hu : IsUnit (algebraMap A B (s * c)) := by
    have := IsLocalization.map_units B (s * c); rwa [Submonoid.coe_mul] at this
  rw [← Ideal.mul_unit_mem_iff_mem _ hu,
    show n * algebraMap A B (s * c) = algebraMap A B (c * a) by
      rw [map_mul, map_mul, ← ha]; ring]
  exact Ideal.mem_map_of_mem _ hca

theorem Tame.down [Algebra.FormallySmooth A B] [Module.FaithfullyFlat A B]
    (h : Tame ((algebraMap A B).comp i)) : Tame i := by
  intro L _ φ hφ n hn
  let _ : Algebra A L := ((fstHom L L L).toRingHom.comp φ).toAlgebra
  have : Nontrivial (L ⊗[A] B) := inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[A] B)
  let L' := (L ⊗[A] B) ⧸ m
  let _ : Field L' := Ideal.Quotient.field m
  let u : L →+* L' := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
  let U : L[ε] →+* L'[ε] :=
    { toFun := fun x ↦ inl (u x.fst) + inr (u x.snd)
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp
      map_mul' := fun x y ↦ by ext <;> simp [mul_comm] }
  let _ : Algebra A L'[ε] := (U.comp φ).toAlgebra
  let f : L'[ε] →ₐ[A] L' :=
    { (fstHom L' L' L').toRingHom with
      commutes' := fun a ↦ by
        change (U (φ a)).fst = Ideal.Quotient.mk m (algebraMap A (L ⊗[A] B) a)
        rw [Algebra.TensorProduct.algebraMap_apply]
        simp [U, u]; rfl }
  let g : B →ₐ[A] L' := (Ideal.Quotient.mkₐ A m).comp Algebra.TensorProduct.includeRight
  have hf : Function.Surjective f := fun x ↦ ⟨inl x, rfl⟩
  have hk : IsNilpotent (RingHom.ker (f : L'[ε] →+* L')) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker (f : L'[ε] →+* L'))).trans ?_
    rw [Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    have hx : x.fst = 0 := hx
    have hy : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp [hx, hy]
  let ψ : B →ₐ[A] L'[ε] := Algebra.FormallySmooth.liftOfSurjective g f hf hk
  have e : ∀ a, ψ (algebraMap A B a) = U (φ a) := fun a ↦ ψ.commutes a
  have := h L' ψ.toRingHom (fun c ↦ by
    change (ψ (algebraMap A B (i c))).snd = 0
    rw [e]; simp [U, hφ]) (algebraMap A B n) (hn.map _)
  change ψ (algebraMap A B n) = 0 at this
  rw [e] at this
  have h1 := congrArg fst this
  have h2 := congrArg snd this
  simp only [U, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, fst_add, fst_inl, fst_inr,
    add_zero, fst_zero, snd_add, snd_inl, snd_inr, zero_add, snd_zero] at h1 h2
  ext
  · exact (map_eq_zero u).mp h1
  · exact (map_eq_zero u).mp h2
end

end Threshold
