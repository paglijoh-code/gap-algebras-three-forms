import Chain.Finite
import Chain.Translate
import Chain.Pole
import Chain.Final
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The chain theorem -/

namespace Chain

universe u
variable {K : Type u} [Field K] [CharZero K] {q : ℕ} {b : ℕ → K}

/-- The chain theorem over an algebraically closed field. -/
theorem isModel_of_isAlgClosed [IsAlgClosed K] (hq : 2 ≤ q) (hb : IsChain q b) : IsModel q b := by
  by_contra h
  obtain ⟨F, _, _, x, hx, hw⟩ := exists_translate hq hb h
  exact no_flat hq b x hx hw fun A hA hp => flat_of_pole hq hb h x hx A hA hp

omit [CharZero K] in
lemma IsChain.map {L : Type*} [CommRing L] (φ : K →+* L) (hb : IsChain q b) :
    IsChain q (fun j => φ (b j)) := by
  have e : ∀ i j, dl i (fun j => φ (b j)) j = φ (dl i b j) := fun i j => dl_map φ i b j
  constructor
  · intro i j; rw [e, e, hb.skew, map_neg]
  · intro i j l
    simp only [e, ← map_mul, ← map_add, hb.jac, map_zero]

/-- **The chain theorem.** Over a field of characteristic zero, a row of gap `q ≥ 2` whose
differences satisfy antisymmetry and the Jacobi identity is one of the three models. -/
theorem isModel (hq : 2 ≤ q) (hb : IsChain q b) : IsModel q b := by
  let φ := algebraMap K (AlgebraicClosure K)
  have inj : Function.Injective φ := φ.injective
  obtain ⟨_, c, h⟩ := isModel_of_isAlgClosed hq (hb.map φ)
  simp only at h
  refine ⟨hb.zero, ?_⟩
  rcases h with h | h | h
  · exact ⟨0, Or.inl fun j hj => inj (by rw [h j hj, map_zero])⟩
  · exact ⟨b 1, Or.inr (Or.inl fun j hj => inj ((h j hj).trans (h 1 le_rfl).symm))⟩
  · have rf0 : rf (((1 : ℕ) : K) + q - 1) q ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      have : ((q + i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast at this ⊢
      rwa [add_sub_cancel_left]
    have mrf : ∀ j : ℕ, φ (rf ((j : K) + q - 1) q) = rf ((j : AlgebraicClosure K) + q - 1) q := by
      intro j; simp [rf, map_prod]
    refine ⟨b 1 * rf (((1 : ℕ) : K) + q - 1) q, Or.inr (Or.inr fun j hj => inj ?_)⟩
    have h1 := h 1 le_rfl
    have r1 : rf (((1 : ℕ) : AlgebraicClosure K) + q - 1) q ≠ 0 := by
      rw [← mrf]; exact (map_ne_zero φ).mpr rf0
    have c1 : φ (b 1) * rf (((1 : ℕ) : AlgebraicClosure K) + q - 1) q = c := by
      rw [h1, div_mul_cancel₀ _ r1, Nat.cast_one, mul_one]
    rw [h j hj, map_div₀, map_mul, map_mul, mrf, mrf, c1, map_natCast]

end Chain
