import Action.Bilateral
import Chain.Translate

/-! # From the translates back to the original sequence -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter

universe u

/-- A transcendental element is the last member of a transcendence basis. -/
lemma exists_base {k E : Type u} [Field k] [CharZero k] [Field E] [IsAlgClosed E] [Algebra k E]
    {t : E} (ht : Transcendental k t) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra L E), IsAlgClosed L ∧ CharZero L ∧
      Transcendental L t ∧ ∀ y : E, IsAlgebraic (Algebra.adjoin L {t}) y := by
  obtain ⟨B, hB, hb⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {t})
    ((algebraicIndependent_singleton_iff (x := fun i : ({t} : Set E) => id (i : E)) ⟨t, rfl⟩).mpr ht)
  have tB : t ∈ B := hB rfl
  let L0 := IntermediateField.adjoin k (B \ {t})
  let L := algebraicClosure L0 E
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  refine ⟨L, inferInstance, inferInstance, (algebraicClosure.isAlgClosure L0 E).isAlgClosed, this,
    ?_, fun y => ?_⟩
  · have h1 : Transcendental (Algebra.adjoin k (B \ {t})) t := by
      have := hb.1.transcendental_adjoin (s := {b : B | (b : E) ≠ t}) (i := ⟨t, tB⟩) (by simp)
      have hs : ((↑) : B → E) '' {b : B | (b : E) ≠ t} = B \ {t} := by
        ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨b, h, e⟩ => e ▸ ⟨b.2, h⟩, fun h => ⟨⟨z, h.1⟩, h.2, rfl⟩⟩
      rwa [hs] at this
    have h2 : Transcendental L0 t := IntermediateField.transcendental_adjoin_iff.mpr h1
    exact fun h => h2 (h.restrictScalars L0)
  · have h := hb.isAlgebraic.isAlgebraic y
    have : IsScalarTower k L E := .of_algebraMap_eq fun _ => rfl
    have le : Algebra.adjoin k (Set.range ((↑) : B → E)) ≤
        (Algebra.adjoin L {t}).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨⟨b, hbB⟩, rfl⟩
      by_cases e : b = t
      · subst e; exact Algebra.subset_adjoin (Set.mem_singleton _)
      · have : b ∈ L0 := IntermediateField.subset_adjoin k _ ⟨hbB, e⟩
        exact (Algebra.adjoin L {t}).algebraMap_mem ((algebraMap L0 L) ⟨b, this⟩)
    exact h.tower_top_of_subalgebra_le le

/-- Ultrapowers of algebraically closed fields are algebraically closed. -/
lemma germ_closed {k : Type u} [Field k] [IsAlgClosed k] (U : Ultrafilter ℕ) :
    IsAlgClosed (Germ (U : Filter ℕ) k) := by
  let φ : (ℕ → k) →+* Germ (U : Filter ℕ) k := Germ.coeRingHom _
  have surj : ∀ z, ∃ f, φ f = z := fun z => by
    induction z using Germ.inductionOn with | _ f => exact ⟨f, rfl⟩
  refine IsAlgClosed.of_exists_root _ fun p hm hp => ?_
  choose c hc using fun i => surj (p.coeff i)
  have hd : p.natDegree ≠ 0 := hp.natDegree_pos.ne'
  let P : ℕ → Polynomial k := fun r => Polynomial.X ^ p.natDegree +
    ∑ i ∈ range p.natDegree, Polynomial.C (c i r) * Polynomial.X ^ i
  have hP : ∀ r, ∃ a, (P r).eval a = 0 := fun r => by
    refine IsAlgClosed.exists_root (P r) ?_
    have hlt : (∑ i ∈ range p.natDegree, Polynomial.C (c i r) * Polynomial.X ^ i).degree <
        (p.natDegree : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
        fun i hi => (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_)
      exact_mod_cast mem_range.mp hi
    simp only [P]
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
    exact_mod_cast hd
  choose a ha using hP
  refine ⟨φ a, ?_⟩
  have e : φ (fun r => (P r).eval (a r)) = p.eval (φ a) := by
    rw [Polynomial.eval_eq_sum_range, sum_range_succ, show p.coeff p.natDegree = 1 from hm, one_mul,
      add_comm]
    have : (fun r => (P r).eval (a r)) = a ^ p.natDegree + ∑ i ∈ range p.natDegree, c i * a ^ i := by
      funext r; simp [P, Polynomial.eval_finsetSum]
    rw [this, map_add, map_pow, map_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [map_mul, map_pow, hc]
  rw [← e, show (fun r => (P r).eval (a r)) = 0 from funext ha, map_zero]

section
variable {k : Type u} [Field k] [CharZero k] {q : ℕ}

/-- The cross-multiplied density formula. -/
def Fits (q : ℕ) (y a l : k) : Prop :=
  rf a q ≠ 0 ∧ y * rf a q = rf (q : k) q * (a + (q - 1) * l)

lemma Fits.eq {y a l : k} (h : Fits q y a l) : y = X q a l := by
  rw [X, eq_div_iff h.1]; exact h.2

lemma fits_X {a l : k} (h : ∀ i : ℕ, a + i ≠ 0) : Fits q (X q a l) a l :=
  ⟨rf_ne_of h q, by rw [X, div_mul_cancel₀ _ (rf_ne_of h q)]⟩

/-- Two formulas that agree on a ray of negative integers agree at `0`. -/
lemma fits_zero (hq : 2 ≤ q) {v : ℤ → k} {c l t m : k} (ht : ∀ n : ℤ, t + n ≠ 0 ∧ v n = X q (t + n) m)
    (h : ∀ n : ℕ, Fits q (v (-(n + 1 : ℕ))) (c + ((-(n + 1 : ℕ) : ℤ) : k)) l) : Fits q (v 0) c l := by
  have hD := D_ne (K := k) hq
  have hq1 := qsub_ne (K := k) hq
  have ft : ∀ n : ℤ, Fits q (v n) (t + n) m := fun n => by
    rw [(ht n).2]
    exact fits_X fun i => by have := (ht (n + i)).1; push_cast at this; rwa [← add_assoc] at this
  -- a polynomial identity in the position
  have key : ∀ z : k, (c + z + (q - 1) * l) * rf (t + z) q = (t + z + (q - 1) * m) * rf (c + z) q := by
    have e := Chain.poly_ext (F := k)
      (P := (Polynomial.C (c + (q - 1) * l) - (Polynomial.X + 1)) *
        rf (Polynomial.C t - (Polynomial.X + 1)) q)
      (Q := (Polynomial.C (t + (q - 1) * m) - (Polynomial.X + 1)) *
        rf (Polynomial.C c - (Polynomial.X + 1)) q) (Eventually.of_forall fun n => by
        have a := h n
        have b := ft (-(n + 1 : ℕ))
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, eval_rf]
        apply mul_left_cancel₀ hD
        have a2 := a.2
        have b2 := b.2
        push_cast at a2 b2
        rw [show c + -((n : k) + 1) = c - (n + 1) by ring] at a2
        rw [show t + -((n : k) + 1) = t - (n + 1) by ring] at b2
        linear_combination (rf (c - (n + 1)) q) * b2 - (rf (t - (n + 1)) q) * a2)
    intro z
    have := congrArg (Polynomial.eval (-z - 1)) e
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, eval_rf] at this
    rw [show t - (-z - 1 + 1) = t + z by ring, show c - (-z - 1 + 1) = c + z by ring] at this
    linear_combination this
  have k0 := key 0
  have f0 := ft 0
  rw [Int.cast_zero, add_zero] at f0
  rw [add_zero, add_zero] at k0
  have hc : ∀ i, i < q → c + (i : k) ≠ 0 := by
    intro i hi h0
    have r0 : rf c q = 0 := prod_eq_zero (mem_range.mpr hi) h0
    have r1 : rf (c + 1) q = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · -- excluded by the ray
        exfalso
        refine (h 0).1 (prod_eq_zero (mem_range.mpr (by omega : 1 < q)) ?_)
        push_cast at h0 ⊢; linear_combination h0
      · refine prod_eq_zero (mem_range.mpr (by omega : i - 1 < q)) ?_
        rw [Nat.cast_sub hp]; push_cast; linear_combination h0
    rw [r0, mul_zero] at k0
    have k1 := key 1
    rw [r1, mul_zero] at k1
    have f1 := (ft 1).1
    rw [Int.cast_one] at f1
    have a := (mul_eq_zero.mp k0).resolve_right f0.1
    have b := (mul_eq_zero.mp k1).resolve_right f1
    exact one_ne_zero (by linear_combination b - a : (1 : k) = 0)
  refine ⟨prod_ne_zero_iff.mpr fun i hi => hc i (mem_range.mp hi), ?_⟩
  apply mul_right_cancel₀ f0.1
  linear_combination rf c q * f0.2 - rf (q : k) q * k0

variable (U : Ultrafilter ℕ)

/-- Limits of translates are actions. -/
lemma limit_rel {x : ℕ → k} (hx : Rel q (wittRow k q) x) {m : ℕ → ℕ} (ht : Tendsto m U atTop) :
    letI : Algebra k (Germ (U : Filter ℕ) k) :=
      ((Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ k)).toAlgebra
    Rel q (fun j => algebraMap k (Germ (U : Filter ℕ) k) (wittRow k q j))
      (fun n : ℤ => Germ.coeRingHom (U : Filter ℕ) fun r => x ((m r : ℤ) + n).toNat) := by
  let φ : (ℕ → k) →+* Germ (U : Filter ℕ) k := Germ.coeRingHom _
  have hφ : ∀ f : ℕ → k, φ f = 0 ↔ ∀ᶠ r in (U : Filter ℕ), f r = 0 := fun f => Germ.coe_eq
  let X : ℤ → ℕ → k := fun n r => x ((m r : ℤ) + n).toNat
  have hX : ∀ j n r, dl j X n r = dl j (fun n => X n r) n := fun j n r =>
    (dl_map (Pi.evalRingHom (fun _ => k) r) j X n).symm
  intro n j hj
  change φ (X n) * dl j (fun n => φ (X n)) (n + q) - dl j (fun n => φ (X n)) n * φ (X (n + _)) +
    φ (fun _ => wittRow k q j) * dl (q + j) (fun n => φ (X n)) n = 0
  rw [dl_map, dl_map, dl_map, ← map_mul, ← map_mul, ← map_mul, ← map_sub, ← map_add, hφ]
  filter_upwards [ht.eventually_ge_atTop n.natAbs] with r hr
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, hX]
  have key : ∀ i : ℕ, X (n + i) r = x (((m r : ℤ) + n).toNat + i) := fun i => by
    simp only [X]; congr 1; omega
  have r0 := hx ((m r : ℤ) + n).toNat j hj
  simp only [Nat.cast_id] at r0
  have a0 := key 0
  rw [Nat.cast_zero, add_zero, add_zero] at a0
  rw [a0, key (q + j), dl_match (n := n) (N := ((m r : ℤ) + n).toNat) j fun i _ => key i, dl_match (q + j) fun i _ => key i,
    dl_match (N := ((m r : ℤ) + n).toNat + q) j fun i _ => ?_]
  · exact r0
  · have := key (q + i)
    push_cast at this
    rw [add_assoc, this, add_assoc]

/-- Los for the density formula. -/
lemma fits_germ {y a l : ℕ → k} :
    Fits q (Germ.coeRingHom (U : Filter ℕ) y : Germ (U : Filter ℕ) k)
      (Germ.coeRingHom (U : Filter ℕ) a) (Germ.coeRingHom (U : Filter ℕ) l) ↔
    ∀ᶠ r in (U : Filter ℕ), Fits q (y r) (a r) (l r) := by
  let φ : (ℕ → k) →+* Germ (U : Filter ℕ) k := Germ.coeRingHom _
  have hφ : ∀ f : ℕ → k, φ f = 0 ↔ ∀ᶠ r in (U : Filter ℕ), f r = 0 := fun f => Germ.coe_eq
  have ev : ∀ (f : ℕ → k) (m : ℕ) (r : ℕ), rf f m r = rf (f r) m := fun f m r =>
    map_rf (Pi.evalRingHom (fun _ => k) r) f m
  change (rf (φ a) q ≠ 0 ∧ φ y * rf (φ a) q = rf (q : Germ (U : Filter ℕ) k) q * (φ a + (q - 1) * φ l)) ↔ _
  rw [← map_natCast φ q, ← map_rf φ, ← map_rf φ, ← map_one φ, ← map_sub, ← map_mul, ← map_mul,
    ← map_add, ← map_mul, ← sub_eq_zero (a := φ _) (b := φ _), ← map_sub, hφ, ne_eq, hφ,
    ← Ultrafilter.eventually_not, ← eventually_and]
  refine eventually_congr (Eventually.of_forall fun r => ?_)
  simp only [Fits, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, ev, Pi.natCast_apply, Pi.one_apply,
    sub_eq_zero, ne_eq]

end
end Action
