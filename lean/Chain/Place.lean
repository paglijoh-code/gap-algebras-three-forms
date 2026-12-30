import Chain.Basic

/-! # S3: a transcendental element has a pole at some place -/

namespace Chain
open Polynomial

theorem exists_place {k F : Type*} [Field k] [Field F] [Algebra k F] (t : F)
    (ht : Transcendental k t) :
    ∃ A : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ A) ∧ t ∉ A := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hu : Transcendental k t⁻¹ := fun h => ht (by simpa using h.inv)
  let S : Subring F := (Algebra.adjoin k {t⁻¹}).toSubring
  have hmem : t⁻¹ ∈ S := Algebra.subset_adjoin rfl
  let I : Ideal S := Ideal.span {⟨t⁻¹, hmem⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one I).mp h)
    have ha' : (a : F) * t⁻¹ = 1 := congrArg Subtype.val ha
    have hmem2 : (a : F) ∈ Algebra.adjoin k {t⁻¹} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem2
    obtain ⟨p, hp⟩ := hmem2
    have hp' : aeval t⁻¹ p = (a : F) := hp
    have h0 : aeval t⁻¹ (p * X - 1) = 0 := by simp [hp', ha']
    have := (transcendental_iff.mp hu) _ h0
    simpa using congrArg (Polynomial.eval 0) this
  obtain ⟨B, hB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨B, fun c => hB (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c), fun ht => ?_⟩
  have hn : t⁻¹ ∈ B.nonunits := hIB ⟨⟨t⁻¹, hmem⟩, Ideal.subset_span rfl, rfl⟩
  exact ((ValuationSubring.inv_mem_nonunits_iff B).mp hn).elim ht0 fun h => h ht

end Chain
