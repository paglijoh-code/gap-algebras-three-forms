import Action.Alt
import Chain.Final

/-! # Interval places stay in a bounded window -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter IsLocalRing

section
variable {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [IsAlgClosed F] [CharZero F]
  [Algebra k F] {q : ℕ}

/-- At places where `c` has a pole, the residue of `y` is a root of a fixed polynomial. -/
lemma res_alg {t : F} (halg : ∀ y : F, IsAlgebraic (Algebra.adjoin k {t}) y)
    (ht : Transcendental k t) (c y : F) :
    ∃ p : Polynomial k, p ≠ 0 ∧ ∀ A : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ A) → c ∉ A →
      y ∈ A → A.valuation (Polynomial.aeval y p) < 1 := by
  by_cases hy : Transcendental k y
  · have hc : IsAlgebraic (Algebra.adjoin k {y}) c :=
      by
      by_cases hty : t = y
      · subst hty; exact halg c
      refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := {t}) (fun z hz => ?_) (halg c)
      obtain rfl : z = t := hz.1
      exact IsAlgebraic.adjoin_singleton ht hy (halg y)
    obtain ⟨r, hr, hi⟩ := hc.exists_integral_multiple
    obtain ⟨p, hp⟩ : ∃ p : Polynomial k, Polynomial.aeval y p = (r : F) := by
      have h2 : (r : F) ∈ Algebra.adjoin k {y} := r.2
      generalize (r : F) = s at h2
      rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
      exact h2
    have r0 : (r : F) ≠ 0 := by simpa using hr
    refine ⟨p, by rintro rfl; exact r0 (by rw [← hp, map_zero]), fun A hA hcA hyA => ?_⟩
    have sub : ∀ z ∈ Algebra.adjoin k {y}, z ∈ A := fun z hz => by
      induction hz using Algebra.adjoin_induction with
      | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact hyA
      | algebraMap a => exact hA a
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    have hm : (r : F) * c ∈ A := by
      obtain ⟨P, hP, he⟩ := hi
      have : IsIntegral A (r • c) := by
        refine ⟨P.map ((algebraMap (Algebra.adjoin k {y}) F).codRestrict A.toSubring
          fun z => sub z z.2), hP.map _, ?_⟩
        rw [Polynomial.eval₂_map]; exact he
      obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
      have : (r : F) * c = z := hz.symm
      rw [this]; exact z.2
    have c1 := not_mem_iff.mp hcA
    rw [hp]
    by_contra hge
    rw [not_lt] at hge
    refine absurd (mem_iff.mp hm) (not_le.mpr ?_)
    rw [map_mul]
    exact lt_of_lt_of_le (by rw [one_mul]; exact c1) (mul_le_mul_left hge _)
  · obtain ⟨d, rfl⟩ := mem_range_of_algebraic hy
    exact ⟨Polynomial.X - Polynomial.C d, Polynomial.X_sub_C_ne_zero d, fun A _ _ _ => by simp⟩

/-- An interval place with parameter `T`: the entries near `0` have density residues. -/
def IP (k : Type*) [Field k] [Algebra k F] (q : ℕ) (x : ℤ → F) (A : ValuationSubring F) (T : ℤ) : Prop :=
  (∀ c : k, algebraMap k F c ∈ A) ∧ ∃ C, ∀ n : ℤ, |n| + 4 * q ≤ |T| → x n ∈ A ∧
    red A (x n) * rf ((n : ResidueField A) + T) q = rf (q : ResidueField A) q * n + C

lemma red_int {A : ValuationSubring F} (n : ℤ) : (n : F) ∈ A ∧ red A (n : F) = n := by
  have h : (n : F) ∈ A := intCast_mem A n
  exact ⟨h, by rw [red_of_mem h]; exact map_intCast (residue A) n⟩

/-- Exact relation between neighbouring residues. -/
lemma IP.step {x : ℤ → F} {A : ValuationSubring F} {T : ℤ} (h : IP k q x A T) {n : ℤ}
    (hn : |n| + 1 + 4 * q ≤ |T|) :
    x n ∈ A ∧ x (n + 1) ∈ A ∧ red A (x (n + 1)) * rf ((n : ResidueField A) + 1 + T) q -
      red A (x n) * rf ((n : ResidueField A) + T) q - rf (q : ResidueField A) q = 0 := by
  obtain ⟨-, C, h⟩ := h
  have a := h n (by omega)
  have b := h (n + 1) (by have := abs_add_le n 1; rw [abs_one] at this; omega)
  refine ⟨a.1, b.1, ?_⟩
  have b2 := b.2
  push_cast at b2
  linear_combination b2 - a.2

/-- A fixed element is regular at all far interval places. -/
lemma far_mem (hq : 2 ≤ q) {x : ℤ → F} (halg : ∀ y : F, IsAlgebraic (Algebra.adjoin k {x 0}) y)
    (ht : Transcendental k (x 0)) (c : F) :
    ∃ B : ℤ, ∀ A T, IP k q x A T → B < |T| → c ∈ A := by
  classical
  obtain ⟨p0, hp0, h0⟩ := res_alg halg ht c (x 0)
  obtain ⟨p1, hp1, h1⟩ := res_alg halg ht c (x 1)
  let P : k → k → Polynomial k := fun a b => Polynomial.C b * rf (Polynomial.X + 1) q -
    Polynomial.C a * rf Polynomial.X q - Polynomial.C (rf (q : k) q)
  have hP : ∀ a b, P a b ≠ 0 := fun a b h => by
    have := congrArg (Polynomial.eval (-1)) h
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
    have D0 := D_ne (K := k) hq
    have e0 : rf (0 : k) (m + 2) = 0 := by rw [rf_succ']; simp
    have e1 : rf (-1 : k) (m + 2) = 0 := by rw [rf_succ', rf_succ']; simp
    simp [P, eval_rf, e0, e1] at this
    exact D0 (by simpa using this)
  let S : Finset k := (p0.roots.toFinset ×ˢ p1.roots.toFinset).biUnion fun ab =>
    (P ab.1 ab.2).roots.toFinset
  have hfin : {T : ℤ | (T : k) ∈ S}.Finite := S.finite_toSet.preimage Int.cast_injective.injOn
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ T ∈ {T : ℤ | (T : k) ∈ S}, |T| ≤ B := by
    obtain ⟨B, hB⟩ := (hfin.image abs).bddAbove
    exact ⟨B, fun T hT => hB ⟨T, hT, rfl⟩⟩
  refine ⟨max B (1 + 4 * q), fun A T hT hlt => ?_⟩
  by_contra hc
  have hA := hT.1
  have := charZero_residue A hA
  obtain ⟨m0, m1, r⟩ := hT.step (n := 0) (by rw [abs_zero]; have := le_max_right B (1 + 4 * q : ℤ); omega)
  rw [zero_add] at m1 r
  have root : ∀ (p : Polynomial k) (y : F), p ≠ 0 → y ∈ A → A.valuation (Polynomial.aeval y p) < 1 →
      ∃ a ∈ p.roots.toFinset, resHom A hA a = red A y := by
    intro p y hp hy hv
    have mem : ∀ p : Polynomial k, Polynomial.aeval y p ∈ A ∧
        red A (Polynomial.aeval y p) = p.eval₂ (resHom A hA) (red A y) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p r a b =>
        rw [map_add, Polynomial.eval₂_add, red_add a.1 b.1, a.2, b.2]; exact ⟨add_mem a.1 b.1, rfl⟩
      | monomial n c =>
        have pw : ∀ n : ℕ, y ^ n ∈ A ∧ red A (y ^ n) = red A y ^ n := fun n => by
          induction n with
          | zero => exact ⟨by simp [one_mem], by simp [red_one]⟩
          | succ n ih => rw [pow_succ, pow_succ, red_mul ih.1 hy, ih.2]; exact ⟨mul_mem ih.1 hy, rfl⟩
        rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, red_mul (hA c) (pw n).1, (pw n).2,
          resHom_apply]
        exact ⟨mul_mem (hA c) (pw n).1, rfl⟩
    have z := (red_eq_zero (mem p).1).mpr hv
    rw [(mem p).2, ← Polynomial.eval_map] at z
    have sp := (IsAlgClosed.splits p).map (resHom A hA)
    have : red A y ∈ (p.map (resHom A hA)).roots :=
      (Polynomial.mem_roots (by simpa using hp)).mpr z
    rw [(IsAlgClosed.splits p).roots_map] at this
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.mp this
    exact ⟨a, by simpa using ha, e⟩
  obtain ⟨a, ha, ea⟩ := root p0 _ hp0 m0 (h0 A hA hc m0)
  obtain ⟨b, hb, eb⟩ := root p1 _ hp1 m1 (h1 A hA hc m1)
  have hTS : (T : k) ∈ S := by
    refine mem_biUnion.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP _ _), Polynomial.IsRoot.def]
    apply (resHom A hA).injective
    rw [← ea, ← eb] at r
    simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_rf, map_sub,
      map_mul, map_rf (resHom A hA), Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, map_add, map_intCast,
      map_natCast, map_one, map_zero]
    rw [← r, Int.cast_zero, zero_add, zero_add, add_comm (T : ResidueField A)]
  have := hB T hTS
  have := le_max_left B (1 + 4 * q : ℤ)
  omega

/-- **Step 5.** -/
theorem bounded (hq : 2 ≤ q) {x : ℤ → F} (hx : Rel q (wittRow F q) x) (hF : ¬ Form q x)
    (halg : ∀ y : F, IsAlgebraic (Algebra.adjoin k {x 0}) y) (ht : Transcendental k (x 0)) :
    ∃ B : ℤ, ∀ A T, IP k q x A T → |T| ≤ B := by
  by_contra hno
  push Not at hno
  have hD := D_ne (K := F) hq
  let V : Polynomial F → Prop := fun p => ∃ B : ℤ, ∀ A T, IP k q x A T → B < |T| →
    A.valuation (p.eval (T : F)) < 1
  have reg : ∀ p : Polynomial F, ∃ B : ℤ, ∀ A T, IP k q x A T → B < |T| → p.eval (T : F) ∈ A := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p r a b =>
      obtain ⟨B, hB⟩ := a
      obtain ⟨B', hB'⟩ := b
      refine ⟨max B B', fun A T h hlt => ?_⟩
      rw [Polynomial.eval_add]
      exact add_mem (hB A T h ((le_max_left _ _).trans_lt hlt)) (hB' A T h ((le_max_right _ _).trans_lt hlt))
    | monomial n c =>
      obtain ⟨B, hB⟩ := far_mem hq halg ht c
      refine ⟨B, fun A T h hlt => ?_⟩
      rw [Polynomial.eval_monomial]
      exact mul_mem (hB A T h hlt) (pow_mem (red_int T).1 _)
  let I : Ideal (Polynomial F) :=
    { carrier := {p | V p}
      zero_mem' := ⟨0, fun A T _ _ => by simp⟩
      add_mem' := by
        rintro p r ⟨B, hB⟩ ⟨B', hB'⟩
        refine ⟨max B B', fun A T h hlt => ?_⟩
        rw [Polynomial.eval_add]
        exact (A.valuation.map_add _ _).trans_lt (max_lt (hB A T h ((le_max_left _ _).trans_lt hlt))
          (hB' A T h ((le_max_right _ _).trans_lt hlt)))
      smul_mem' := by
        rintro p r ⟨B, hB⟩
        obtain ⟨B', hB'⟩ := reg p
        refine ⟨max B B', fun A T h hlt => ?_⟩
        rw [smul_eq_mul, Polynomial.eval_mul, map_mul]
        exact (mul_le_mul_left (mem_iff.mp (hB' A T h ((le_max_right _ _).trans_lt hlt))) _).trans_lt
          (by rw [one_mul]; exact hB A T h ((le_max_left _ _).trans_lt hlt)) }
  have hI : I ≠ ⊤ := fun h => by
    obtain ⟨B, hB⟩ : V 1 := (Ideal.eq_top_iff_one I).mp h
    obtain ⟨A, T, h1, h2⟩ := hno B
    have := hB A T h1 h2
    simp at this
  obtain ⟨t, htI⟩ : ∃ t : F, ∀ p, V p → p.eval t = 0 := by
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
    have hgu : g.degree ≠ 0 := fun h => hI (by
      rw [hg]; exact Ideal.span_singleton_eq_top.mpr (Polynomial.isUnit_iff_degree_eq_zero.mpr h))
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root g hgu
    refine ⟨t, fun p hp => ?_⟩
    have : p ∈ I := hp
    rw [hg] at this
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp this
    rw [Polynomial.eval_mul, ht.eq_zero, zero_mul]
  have g : ∀ n : ℤ, x (n + 1) * rf ((n : F) + 1 + t) q - x n * rf ((n : F) + t) q - rf (q : F) q = 0 := by
    intro n
    have := htI (Polynomial.C (x (n + 1)) * rf (Polynomial.X + Polynomial.C ((n : F) + 1)) q -
      Polynomial.C (x n) * rf (Polynomial.X + Polynomial.C (n : F)) q - Polynomial.C (rf (q : F) q))
      ⟨|n| + 1 + 4 * q, fun A T h hlt => by
        obtain ⟨m0, m1, r⟩ := h.step (n := n) hlt.le
        have := charZero_residue A h.1
        have a1 := red_rf (A := A) (z := T + ((n : F) + 1)) (by
          have := (red_int (A := A) (T + (n + 1))).1; push_cast at this; exact this) q
        have a2 := red_rf (A := A) (z := T + (n : F)) (by
          have := (red_int (A := A) (T + n)).1; push_cast at this; exact this) q
        have a3 := red_rf (A := A) (natCast_mem A q) q
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_rf,
          Polynomial.eval_add, Polynomial.eval_X]
        have b1 := mul_mem m1 a1.1
        have b2 := mul_mem m0 a2.1
        rw [← red_eq_zero (sub_mem (sub_mem b1 b2) a3.1), red_sub (sub_mem b1 b2) a3.1, red_sub b1 b2,
          red_mul m1 a1.1, red_mul m0 a2.1, a1.2, a2.2, a3.2, red_natCast]
        have e1 : red A (T + ((n : F) + 1)) = (n : ResidueField A) + 1 + T := by
          have := (red_int (A := A) (T + (n + 1))).2; push_cast at this; rw [this]; ring
        have e2 : red A (T + (n : F)) = (n : ResidueField A) + T := by
          have := (red_int (A := A) (T + n)).2; push_cast at this; rw [this]; ring
        rw [e1, e2]; exact r⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_rf,
          Polynomial.eval_add, Polynomial.eval_X] at this
    rwa [add_comm t, add_comm t] at this
  -- far to the right `t + n` is nonzero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ n : ℕ, t + m + n ≠ 0 := by
    by_cases h : ∃ j : ℤ, t = j
    · obtain ⟨j, rfl⟩ := h
      exact ⟨1 - j, fun n h => by
        have : ((j + (1 - j) + n : ℤ) : F) = 0 := by push_cast at h ⊢; exact h
        have := Int.cast_eq_zero.mp this
        omega⟩
    · exact ⟨0, fun n h' => h ⟨-n, by push_cast at h' ⊢; linear_combination h'⟩⟩
  refine hF (form_of_ray hq hx m (z := t + m) (C := x m * rf (t + m) q) fun n => ⟨hm n, ?_⟩)
  induction n with
  | zero => simp
  | succ n ih =>
    have := g (m + n)
    push_cast at this ⊢
    rw [show (m : F) + n + 1 + t = t + m + (n + 1) by ring, show (m : F) + n + t = t + m + n by ring] at this
    rw [← add_assoc m]
    linear_combination this + ih

/-- A nonflat place with a pole is an interval place. -/
lemma alt_IP (hq : 2 ≤ q) {x : ℤ → F} (hx : Rel q (wittRow F q) x) (hF : ¬ Form q x)
    {A : ValuationSubring F} (hA : ∀ c : k, algebraMap k F c ∈ A) (hp : ∃ n, x n ∉ A)
    (hfl : ¬ Flat A x) : ∃ f T : ℤ, |f| ≤ |T| + q ∧ IP k q x A T ∧
      ∃ C, ∀ n, f + 3 * q ≤ n → x n ∈ A ∧ red A (x n) * rf ((n : ResidueField A) + (1 - q - f)) q =
        rf (q : ResidueField A) q * n + C := by
  obtain ⟨f, g, -, h1, h2, ⟨C, hC⟩, C', hC'⟩ := (alt hq hA hF hx hp).resolve_left hfl
  rcases le_total 0 f with h0 | h0
  · refine ⟨f, -g, ?_, ⟨hA, C', fun n hn => ?_⟩, C, hC⟩
    · rw [abs_neg, abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; omega
    · rw [abs_neg, abs_of_nonneg (h0.trans h1)] at hn
      have := le_abs_self n
      simpa using hC' n (by omega)
  · refine ⟨f, 1 - q - f, ?_, ⟨hA, C, fun n hn => ?_⟩, C, hC⟩
    · have := le_abs_self (f - 1 + q : ℤ); have := neg_abs_le (1 - q - f : ℤ)
      have := le_abs_self (1 - q - f : ℤ)
      rw [abs_of_nonpos h0]; omega
    · have := neg_abs_le n
      have a : |(1 - q - f : ℤ)| ≤ q - f := abs_le.mpr ⟨by omega, by omega⟩
      simpa using hC n (by omega)

end
end Action
