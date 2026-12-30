import Chain.Tail
import Chain.Finite

/-! # S3: a chain that is not a model has a translate with a transcendental difference -/

namespace Chain
open Filter Polynomial

universe u
variable {K : Type u} [Field K] [CharZero K] {q : ℕ} {b : ℕ → K}

/-- (R) for a sequence that agrees with the row on a window. -/
lemma rel_match (hb : Rel q b b) {z : ℤ → K} {n : ℤ} {N k : ℕ} (hk : 1 ≤ k)
    (key : ∀ i : ℕ, i ≤ q + k → z (n + i) = b (N + i)) :
    z n * dl k z (n + (q : ℤ)) - dl k z n * z (n + ((q + k : ℕ) : ℤ)) + b k * dl (q + k) z n
      = 0 := by
  have r0 := hb N k hk
  simp only [Nat.cast_id] at r0
  have a0 := key 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at a0
  rw [a0, key (q + k) le_rfl, dl_match k fun i hi => key i (by omega),
    dl_match (q + k) key, dl_match (N := N + q) k fun i hi => ?_]
  · exact r0
  · have := key (q + i) (by omega)
    push_cast at this
    rw [add_assoc, this, add_assoc]

/-- If a chain is not a model then `Δ b` has infinitely many values. -/
lemma infinite_diff [IsAlgClosed K] (hq : 2 ≤ q) (hb : IsChain q b) (h : ¬ IsModel q b) :
    (Set.range (dl 1 b)).Infinite := by
  intro hf
  obtain ⟨c, hc⟩ := eventually_const_of_finite (by omega) (hb.sub 1)
    (hf.subset (by rintro _ ⟨j, rfl⟩; exact ⟨j + 1, rfl⟩))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  have key : ∀ i : ℕ, b (N + 1 + i) = b (N + 1) - c * i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hN (N + i) (by omega)
      rw [show N + i + 1 = N + 1 + i by ring, dl_one] at this
      rw [← add_assoc, Nat.cast_succ]
      linear_combination ih - this
  refine h (model_of_rational (F := K) hq hb (C (b (N + 1) + c * (N + 1)) - C c * X) 1
    one_ne_zero ?_)
  filter_upwards [eventually_ge_atTop (N + 1)] with j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [Algebra.algebraMap_self, RingHom.id_apply, eval_one, mul_one, eval_sub, eval_mul,
    eval_C, eval_X, key]
  push_cast; ring

theorem exists_translate [IsAlgClosed K] (hq : 2 ≤ q) (hb : IsChain q b) (h : ¬ IsModel q b) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (x : ℤ → F),
      Rel q (fun k => algebraMap K F (b k)) x ∧ Transcendental K (x 0 - x 1) := by
  have hinf := infinite_diff hq hb h
  let g := hinf.natEmbedding
  choose m hm using fun r => (g r).2
  have hd : Function.Injective fun r => dl 1 b (m r) := fun r s hrs => by
    simp only [hm] at hrs; exact g.injective (Subtype.ext hrs)
  have hmi : Function.Injective m := fun r s hrs => hd (by simp only [hrs])
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  have ht : Tendsto m U atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hmi.tendsto_cofinite.mono_left hU
  let φ : (ℕ → K) →+* Germ (U : Filter ℕ) K := Germ.coeRingHom _
  let ψ : K →+* Germ (U : Filter ℕ) K := φ.comp (Pi.constRingHom ℕ K)
  let _ : Algebra K (Germ (U : Filter ℕ) K) := ψ.toAlgebra
  have hφ : ∀ f : ℕ → K, φ f = 0 ↔ ∀ᶠ r in (U : Filter ℕ), f r = 0 := fun f => Germ.coe_eq
  let X : ℤ → ℕ → K := fun n r => b ((m r : ℤ) + n).toNat
  have hX : ∀ k n r, dl k X n r = dl k (fun n => X n r) n := fun k n r =>
    (dl_map (Pi.evalRingHom (fun _ => K) r) k X n).symm
  refine ⟨Germ (U : Filter ℕ) K, inferInstance, inferInstance, fun n => φ (X n), ?_, ?_⟩
  · intro n k hk
    rw [dl_map, dl_map, dl_map]
    have : (algebraMap K (Germ (U : Filter ℕ) K)) (b k) = φ (fun _ => b k) := rfl
    beta_reduce
    rw [this, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add, hφ]
    filter_upwards [ht.eventually_ge_atTop n.natAbs] with r hr
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hX]
    exact rel_match (z := fun n => X n r) (N := ((m r : ℤ) + n).toNat) hb.rel hk fun i _ => by
      simp only [X]; congr 1; omega
  · rw [transcendental_iff]
    intro p hp
    have e1 : φ (X 0) - φ (X 1) = φ (fun r => dl 1 b (m r)) := by
      rw [← map_sub]; congr 1
    have e2 : aeval (φ fun r => dl 1 b (m r)) p = φ (fun r => p.eval (dl 1 b (m r))) := by
      rw [aeval_def, eval₂_eq_sum_range]
      have : (fun r => p.eval (dl 1 b (m r))) = ∑ i ∈ Finset.range (p.natDegree + 1),
          (fun _ => p.coeff i) * (fun r => dl 1 b (m r)) ^ i := by
        funext r
        simp [eval_eq_sum_range]
      rw [this, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow]; rfl
    rw [e1, e2, hφ] at hp
    by_contra hp0
    have hfin : {r : ℕ | p.eval (dl 1 b (m r)) = 0}.Finite := by
      classical
      refine (p.roots.toFinset.finite_toSet.preimage hd.injOn).subset fun r hr => ?_
      simpa [hp0] using hr
    obtain ⟨r, h1, h2⟩ := (hp.and (hU hfin.compl_mem_cofinite)).exists
    exact h2 h1

end Chain
