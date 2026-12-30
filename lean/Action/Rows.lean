import Action.Alt
import Chain.Ratio

/-! # The commuting tail and the shift -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter

section Ring
variable {K : Type*} [CommRing K]

/-- A property that passes from `n > j` to `j` holds everywhere if it holds on a ray. -/
lemma descend {P : ℕ → Prop} {N : ℕ} (h : ∀ n, N ≤ n → P n)
    (st : ∀ j, (∀ n, j < n → P n) → P j) : ∀ n, P n := by
  induction N with
  | zero => exact fun n => h n (Nat.zero_le n)
  | succ N ih =>
    refine ih fun n hn => ?_
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · exact st _ fun m hm => h m hm
    · exact h n hn

/-- A sequence all of whose products at distance `≥ q` vanish solves the commuting equation. -/
lemma rel_of_products {ι : Type*} [AddCommMonoidWithOne ι] {q : ℕ} {x : ι → K}
    (h : ∀ (m : ι) (d : ℕ), q ≤ d → x m * x (m + d) = 0) : Rel q 0 x := by
  intro n k _
  rw [dl_eq_sum k x (n + (q : ι)), dl_eq_sum k x n, mul_sum, sum_mul]
  have a : ∀ i ∈ range (k + 1), x n * ((-1) ^ i * (k.choose i : K) * x (n + q + i)) = 0 :=
    fun i _ => by
      have := h n (q + i) (by omega)
      rw [Nat.cast_add, ← add_assoc] at this
      linear_combination ((-1) ^ i * (k.choose i : K)) * this
  have b : ∀ i ∈ range (k + 1), (-1) ^ i * (k.choose i : K) * x (n + i) * x (n + (q + k : ℕ)) = 0 :=
    fun i hi => by
      have hi := mem_range.mp hi
      have := h (n + i) (q + k - i) (by omega)
      rw [add_assoc, ← Nat.cast_add, show i + (q + k - i) = q + k by omega] at this
      linear_combination ((-1) ^ i * (k.choose i : K)) * this
  rw [sum_eq_zero a, sum_eq_zero b]; simp

end Ring

variable {K : Type*} [Field K] [CharZero K] {q : ℕ}

/-- Constants are actions, for every row. -/
lemma rel_const (q : ℕ) (b : ℕ → K) (c : K) : Rel q b (fun _ : ℕ => c) := by
  intro n k hk
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [dl_const, dl_const, ← add_assoc, dl_const]; ring

/-- **Finite support on `ℕ`** (Lemma 4.1). -/
theorem finite_support_nat {x : ℕ → K} {f h : ℕ} (hf : x f ≠ 0) (hh : x h ≠ 0)
    (lo : ∀ n < f, x n = 0) (hi : ∀ n > h, x n = 0) : Rel q 0 x ↔ h < f + q := by
  constructor
  · intro hx
    by_contra hlt
    refine hh ?_
    have := supp_zero (w := fun i : ℕ => x (i + (f + q))) (N := h + 1) (K := h + 1)
      (fun n hn => hi _ (by omega)) (fun k hk => by
        have r := hx f k (by omega)
        simp only [Nat.cast_id] at r
        rw [hi (f + (q + k)) (by omega)] at r
        rw [dl_shift, zero_add]
        simpa [hf] using r) (h - f - q)
    simpa [show h - f - q + (f + q) = h by omega] using this
  · intro hlt
    refine rel_of_products fun m d hd => ?_
    simp only [Nat.cast_id]
    by_cases h1 : m < f
    · rw [lo m h1, zero_mul]
    · rw [hi (m + d) (by omega), mul_zero]

/-- **Finite support on `ℤ`** (Lemma 4.1). -/
theorem finite_support_int {x : ℤ → K} {f h : ℤ} (hf : x f ≠ 0) (hh : x h ≠ 0)
    (lo : ∀ n < f, x n = 0) (hi : ∀ n > h, x n = 0) : Rel q 0 x ↔ h < f + q := by
  refine ⟨fun hx => block_int hx hf hh hi, fun hlt => rel_of_products fun m d hd => ?_⟩
  by_cases h1 : m < f
  · rw [lo m h1, zero_mul]
  · rw [hi (m + d) (by omega), mul_zero]

/-- Differences of `1 / rf z q`. -/
lemma dl_inv {z : K} (hz : ∀ i : ℕ, z + i ≠ 0) (q k n : ℕ) :
    dl k (fun i : ℕ => 1 / rf (z + i) q) n * rf (z + n) (q + k) = rf (q : K) k := by
  have hz' : ∀ n i : ℕ, z + n + i ≠ 0 := fun n i => by
    have := hz (n + i); push_cast at this; rwa [← add_assoc] at this
  induction k generalizing n with
  | zero => rw [dl_zero, add_zero, div_mul_cancel₀ _ (rf_ne_of (hz' n) q)]; simp [rf]
  | succ k ih =>
    have a := ih n
    have b := ih (n + 1)
    have e1 := rf_succ (z + n) (q + k)
    have e2 := rf_succ' (z + n) (q + k)
    rw [show z + ((n + 1 : ℕ) : K) = z + n + 1 by push_cast; ring] at b
    rw [dl_succ, sub_mul, ← add_assoc q k 1, rf_succ (q : K) k]
    nth_rewrite 1 [e1]
    rw [e2]
    push_cast
    linear_combination (z + n + (q + k)) * a - (z + n) * b

/-- The sequences `C / rf (n + a) q` solve the commuting equation. -/
theorem rel_inv {a : K} (ha : ∀ i : ℕ, a + i ≠ 0) (q : ℕ) (C : K) :
    Rel q 0 (fun n : ℕ => C / rf (n + a) q) := by
  have key : Rel q 0 (fun n : ℕ => 1 / rf (a + n) q) := by
    intro n k _
    simp only [Nat.cast_id]
    have hz' : ∀ n i : ℕ, a + n + i ≠ 0 := fun n i => by
      have := ha (n + i); push_cast at this; rwa [← add_assoc] at this
    have a2 := dl_inv ha q k (n + q)
    have a3 := dl_inv ha q k n
    have r1 := rf_add (a + n) q (q + k)
    have r2 := rf_add (a + n) (q + k) q
    rw [show q + k + q = q + (q + k) by ring] at r2
    rw [show a + ((n + q : ℕ) : K) = a + n + q by push_cast; ring] at a2
    rw [show a + ((n + (q + k) : ℕ) : K) = a + n + ((q + k : ℕ) : K) by push_cast; ring]
    have n1 := rf_ne_of (hz' n) q
    have n2 : rf (a + n + ((q + k : ℕ) : K)) q ≠ 0 := rf_ne_of (fun i => by
      have := hz' n (q + k + i); push_cast at this ⊢; convert this using 1; ring) q
    have n3 := rf_ne_of (hz' n) (q + (q + k))
    generalize dl k (fun i : ℕ => 1 / rf (a + i) q) (n + q) = d1 at *
    generalize dl k (fun i : ℕ => 1 / rf (a + i) q) n = d2 at *
    rw [Pi.zero_apply, zero_mul, add_zero, sub_eq_zero, one_div_mul_eq_div, mul_one_div,
      div_eq_div_iff n1 n2]
    refine mul_right_cancel₀ n3 ?_
    calc _ = (d1 * rf (a + n + q) (q + k)) * rf (a + n + ((q + k : ℕ) : K)) q * rf (a + n) q := by
          rw [r1]; ring
      _ = _ := by rw [a2, ← a3, r2]; ring
  intro n k hk
  have h := key n k hk
  have e : (fun n : ℕ => C / rf ((n : K) + a) q) = fun n : ℕ => C * (1 / rf (a + n) q) :=
    funext fun n => by rw [add_comm (n : K) a]; ring
  rw [e]
  simp only [dl_smul, Pi.zero_apply, zero_mul, add_zero] at h ⊢
  linear_combination C ^ 2 * h

/-- The list for the commuting tail. -/
def CommutingForm (q : ℕ) (x : ℕ → K) : Prop :=
  (∃ c, ∀ n, x n = c) ∨
  (∃ C a : K, C ≠ 0 ∧ (∀ n : ℕ, a ≠ -n) ∧ ∀ n : ℕ, x n = C / rf (n + a) q) ∨
  ∃ f, ∀ n, x n ≠ 0 → f ≤ n ∧ n < f + q

/-- The list for the shift. -/
def ShiftForm (x : ℕ → K) : Prop := (∃ c, ∀ n, x n = c) ∨ ∀ n, 1 ≤ n → x n = 1

lemma ne_neg_iff {a : K} : (∀ n : ℕ, a ≠ -n) ↔ ∀ n : ℕ, a + n ≠ 0 :=
  forall_congr' fun _ => not_congr eq_neg_iff_add_eq_zero

/-- **Theorem 1.1 (1), the commuting tail.** -/
theorem commuting_iff (hq : 2 ≤ q) (x : ℕ → K) : Rel q 0 x ↔ CommutingForm q x := by
  classical
  constructor
  · intro hx
    by_cases hfin : ∃ N, ∀ n ≥ N, x n = 0
    · right; right
      by_cases h0 : ∀ n, x n = 0
      · exact ⟨0, fun n hn => absurd (h0 n) hn⟩
      push Not at h0
      obtain ⟨N, hN⟩ := hfin
      let f := Nat.find h0
      have hf : x f ≠ 0 := Nat.find_spec h0
      refine ⟨f, fun n hn => ⟨Nat.find_min' h0 hn, ?_⟩⟩
      let h := Nat.findGreatest (fun n => x n ≠ 0) N
      have nN : ∀ n, x n ≠ 0 → n ≤ N := fun n hn => by
        by_contra h; exact hn (hN n (by omega))
      have hh : x h ≠ 0 := Nat.findGreatest_spec (P := fun n => x n ≠ 0) (nN f hf) hf
      have hi : ∀ n, x n ≠ 0 → n ≤ h := fun n hn => Nat.le_findGreatest (nN n hn) hn
      have := (finite_support_nat (q := q) hf hh (fun n hn => not_not.mp (Nat.find_min h0 hn))
        (fun n hn => by by_contra h'; exact absurd (hi n h') (by omega))).mp hx
      have := hi n hn
      omega
    · push Not at hfin
      have one : ∀ j, x j * (2 * x (j + q + 1) - x (j + q)) = x (j + 1) * x (j + q + 1) := fun j => by
        have := hx j 1 le_rfl
        simp only [dl_one, Nat.cast_id, Pi.zero_apply, ← add_assoc] at this
        linear_combination -this
      obtain ⟨N, ⟨C, hC, h⟩ | ⟨a, C, hC, h⟩⟩ := commuting_ray hq x hx hfin
      · left
        refine ⟨C, descend h fun j hj => ?_⟩
        have := one j
        rw [hj (j + q + 1) (by omega), hj (j + q) (by omega), hj (j + 1) (by omega)] at this
        exact mul_right_cancel₀ hC (by linear_combination this)
      · right; left
        have all : ∀ n : ℕ, (n : K) + a ≠ 0 ∧ x n * rf ((n : K) + a) q = C := by
          refine descend h fun j hj => ?_
          have o := one j
          have h1 := (hj (j + 1) (by omega)).2
          have h2 := hj (j + q) (by omega)
          have h3 := (hj (j + q + 1) (by omega)).2
          have z2 := h2.1
          have h2 := h2.2
          push_cast at h1 h2 h3 z2
          rw [show (j : K) + 1 + a = j + a + 1 by ring] at h1
          rw [show (j : K) + q + a = j + a + q by ring] at h2 z2
          rw [show (j : K) + q + 1 + a = j + a + q + 1 by ring] at h3
          have e1 := (rf_succ ((j : K) + a + q) q).symm.trans (rf_succ' _ q)
          have e2 := (rf_succ ((j : K) + a) q).symm.trans (rf_succ' _ q)
          have r3 : rf ((j : K) + a + q + 1) q ≠ 0 := right_ne_zero_of_mul (h3.symm ▸ hC)
          have x1 : x (j + 1) ≠ 0 := left_ne_zero_of_mul (h1.symm ▸ hC)
          have x3 : x (j + q + 1) ≠ 0 := left_ne_zero_of_mul (h3.symm ▸ hC)
          generalize (j : K) + a = z at *
          have e3 : x (j + q) * (z + q) = x (j + q + 1) * (z + q + q) := by
            refine mul_right_cancel₀ r3 ?_
            linear_combination -x (j + q) * e1 + (z + q + q) * h2 - (z + q + q) * h3
          have e4 : x j * z = x (j + 1) * (z + q) := by
            refine mul_right_cancel₀ x3 ?_
            linear_combination (z + q) * o + x j * e3
          refine ⟨fun h0 => mul_ne_zero x1 z2 (by rw [← e4, h0, mul_zero]), ?_⟩
          refine mul_right_cancel₀ z2 ?_
          linear_combination x j * e2 + rf (z + 1) q * e4 + (z + q) * h1
        refine ⟨C, a, hC, ne_neg_iff.mpr fun n => by rw [add_comm]; exact (all n).1, fun n => ?_⟩
        rw [← (all n).2, mul_div_cancel_right₀]
        exact right_ne_zero_of_mul ((all n).2.symm ▸ hC)
  · rintro (⟨c, h⟩ | ⟨C, a, -, ha, h⟩ | ⟨f, h⟩)
    · rw [funext h]; exact rel_const q 0 c
    · rw [funext h]; exact rel_inv (ne_neg_iff.mp ha) q C
    · refine rel_of_products fun m d hd => ?_
      by_contra hne
      have h1 := h _ (left_ne_zero_of_mul hne)
      have h2 := h _ (right_ne_zero_of_mul hne)
      simp only [Nat.cast_id] at h2
      omega

/-- **Theorem 1.1 (2), the shift.** -/
theorem shift_iff (hq : 2 ≤ q) (x : ℕ → K) : Rel q (shiftRow K) x ↔ ShiftForm x := by
  have b1 : ∀ k, 1 ≤ k → shiftRow K k = 1 := fun k hk => by
    simp [shiftRow, show k ≠ 0 by omega]
  constructor
  · intro hx
    have R : ∀ n k, 1 ≤ k → x n * dl k x (n + q) - dl k x n * x (n + q + k) + dl (q + k) x n = 0 :=
      fun n k hk => by
        have := hx n k hk
        rwa [b1 k hk, one_mul, Nat.cast_id, Nat.cast_id, ← add_assoc] at this
    -- the differences solve the commuting equation of the next gap
    have hy : Rel (q + 1) 0 (dl 1 x) := by
      intro n k hk
      have r1 := R n (k + 1) (by omega)
      have r2 := R (n + 1) (k + 1) (by omega)
      have r3 := R n (k + 2) (by omega)
      simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero, ← dl_add, dl_one]
      rw [show k + 2 = k + 1 + 1 by ring, ← add_assoc q (k + 1) 1, dl_succ (k + 1) x, dl_succ (k + 1) x,
        dl_succ (q + (k + 1)) x] at r3
      rw [show n + 1 + q = n + q + 1 by ring] at r2
      rw [show n + (q + 1) = n + q + 1 by ring, show n + (q + 1 + k) = n + q + (k + 1) by ring]
      rw [show n + q + 1 + (k + 1) = n + q + (k + 1) + 1 by ring] at r2
      rw [show n + q + (k + 1 + 1) = n + q + (k + 1) + 1 by ring] at r3
      linear_combination r1 - r2 - r3
    have ev : ∃ N c, ∀ n, N ≤ n → x n = c := by
      have fromdiff : ∀ {N : ℕ} {u : ℕ → K}, (∀ n ≥ N, x n - x (n + 1) = u n - u (n + 1)) →
          ∀ n ≥ N, x n = u n + (x N - u N) := fun {N u} h n hn => by
        induction n, hn using Nat.le_induction with
        | base => ring
        | succ n hn ih => linear_combination ih - h n hn
      by_cases hfin : ∃ N, ∀ n ≥ N, dl 1 x n = 0
      · obtain ⟨N, h⟩ := hfin
        exact ⟨N, x N, fun n hn => by
          simpa using fromdiff (u := fun _ => 0) (fun n hn => by simpa [dl_one] using h n hn) n hn⟩
      push Not at hfin
      exfalso
      obtain ⟨N, ⟨s, hs, h⟩ | ⟨a, C, hC, h⟩⟩ := commuting_ray (by omega) _ hy hfin
      · have lin := fromdiff (u := fun n : ℕ => -(n : K) * s) (N := N) fun n hn => by
          have := h n hn; rw [dl_one] at this; rw [this]; push_cast; ring
        have r := R N 1 le_rfl
        have z : dl (q + 1) x N = 0 := by
          rw [dl_add]
          obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
          rw [dl_congr (g := fun _ => s) (p + 1) N fun i _ => h _ (by simp), dl_const]
        rw [z, h N le_rfl, h (N + q) (by omega), lin (N + q + 1) (by omega)] at r
        have : s ^ 2 * ((q + 1 : ℕ) : K) = 0 := by push_cast at r ⊢; linear_combination r
        exact mul_ne_zero (pow_ne_zero 2 hs) (Nat.cast_ne_zero.mpr (by omega)) this
      · -- a rational tail
        have q0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        let z : K := N + a
        have hz : ∀ i : ℕ, z + i ≠ 0 := fun i => by
          have := (h (N + i) (by omega)).1; push_cast at this
          simpa only [z, add_right_comm] using this
        let w : ℕ → K := fun i => 1 / rf (z + i) q
        obtain ⟨c, hc⟩ : ∃ c, ∀ i, x (i + N) = c + C / q * w i := by
          have st : ∀ i, x (i + N) - x (i + 1 + N) = C / q * (w i - w (i + 1)) := fun i => by
            have h1 := (h (i + N) (by omega)).2
            have h2 := dl_inv hz q 1 i
            rw [dl_one] at h1 h2
            rw [show ((i + N : ℕ) : K) + a = z + i by simp only [z]; push_cast; ring] at h1
            have r : rf (z + i) (q + 1) ≠ 0 := rf_ne_of (fun j => by
              have := hz (i + j); push_cast at this; rwa [← add_assoc] at this) _
            rw [rf_one] at h2
            rw [show i + 1 + N = i + N + 1 by ring]
            refine mul_right_cancel₀ r ?_
            rw [h1, mul_assoc]
            change _ = C / q * ((w i - w (i + 1)) * _)
            change (w i - w (i + 1)) * _ = _ at h2
            rw [h2, div_mul_cancel₀ _ q0]
          refine ⟨x N - C / q * w 0, fun i => ?_⟩
          induction i with
          | zero => rw [zero_add]; ring
          | succ i ih => linear_combination ih - st i
        have hw : Rel q 0 w := by
          have := rel_inv hz q 1
          simpa only [add_comm _ z] using this
        have key : ∀ i : ℕ, c * (q : K) * (rf (z + i) q - rf (z + i + q + 1) q) + rf (q : K) (q + 1) = 0 := by
          intro i
          have r := (hx.shift N) i 1 le_rfl
          have r0 := hw i 1 le_rfl
          rw [b1 1 le_rfl, one_mul] at r
          have e : (fun j : ℕ => x (j + N)) = fun j => c + C / q * w j := funext hc
          have dk : ∀ k n, 1 ≤ k → dl k (fun j => c + C / q * w j) n = C / q * dl k w n :=
            fun k n hk => by
              obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
              rw [dl_fadd, dl_const, zero_add, dl_smul]
          rw [e, dk 1 _ le_rfl, dk 1 _ le_rfl, dk (q + 1) _ (by omega)] at r
          simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero] at r r0
          have Cq : C / q ≠ 0 := div_ne_zero hC q0
          have r' : c * (dl 1 w (i + q) - dl 1 w i) + dl (q + 1) w i = 0 := by
            refine (mul_eq_zero.mp ?_).resolve_left Cq
            linear_combination r - (C / q) ^ 2 * r0
          have d1 := dl_inv hz q 1 (i + q)
          have d2 := dl_inv hz q 1 i
          have d3 := dl_inv hz q (q + 1) i
          rw [rf_one] at d1 d2
          rw [show z + ((i + q : ℕ) : K) = z + i + q by push_cast; ring] at d1
          have s1 := rf_add (z + i) q (q + 1)
          have s2 := rf_add (z + i) (q + 1) q
          rw [show q + 1 + q = q + (q + 1) by ring] at s2
          push_cast at s2
          rw [show z + (i : K) + ((q : K) + 1) = z + i + q + 1 by ring] at s2
          change dl 1 w (i + q) * _ = _ at d1
          change dl 1 w i * _ = _ at d2
          change dl (q + 1) w i * _ = _ at d3
          linear_combination rf (z + i) (q + (q + 1)) * r' - c * dl 1 w (i + q) * s1
            + c * dl 1 w i * s2 - c * rf (z + i) q * d1 + c * rf (z + i + q + 1) q * d2 - d3
        have poly : ∀ y : K, c * (q : K) * (rf y q - rf (y + q + 1) q) + rf (q : K) (q + 1) = 0 := by
          let P : Polynomial K := Polynomial.C (c * q) * (rf (Polynomial.C z + Polynomial.X) q
            - rf (Polynomial.C z + Polynomial.X + Polynomial.C (q : K) + 1) q)
            + Polynomial.C (rf (q : K) (q + 1))
          have hP : P = 0 := poly_ext (Eventually.of_forall fun n => by
            have := key n
            simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_C, eval_rf, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero]
            exact this)
          intro y
          have := congrArg (Polynomial.eval (y - z)) hP
          simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_C, eval_rf, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
            add_sub_cancel] at this
          exact this
        have p0 := poly 0
        have p1 := poly (1 - q)
        obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
        have v0 : rf (0 : K) (p + 1) = 0 := by rw [rf_succ', zero_mul]
        have v1 : rf (1 - ((p + 1 : ℕ) : K)) (p + 1) = 0 := by rw [rf_succ]; push_cast; ring
        rw [v0, zero_add, rf_succ' _ (p + 1)] at p0
        rw [v1, show (1 : K) - ((p + 1 : ℕ) : K) + ((p + 1 : ℕ) : K) + 1 = 2 by ring,
          rf_succ' _ (p + 1)] at p1
        have cast : ∀ m : ℕ, rf (m : K) (p + 1) = ((∏ i ∈ range (p + 1), (m + i) : ℕ) : K) :=
          fun m => by simp [rf]
        have lt : ∏ i ∈ range (p + 1), (2 + i) < ∏ i ∈ range (p + 1), (p + 1 + 1 + i) :=
          prod_lt_prod₀ (fun i _ => by omega) (fun i _ => by omega) ⟨0, by simp, by omega⟩
        have c1 := cast 2
        have c2 := cast (p + 1 + 1)
        rw [Nat.cast_add (p + 1) 1, Nat.cast_one] at c2
        rw [Nat.cast_ofNat] at c1
        rw [c2] at p0 p1
        rw [c1] at p1
        have B0 : ((∏ i ∈ range (p + 1), (p + 1 + 1 + i) : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        have c1' : c = 1 := by
          refine mul_right_cancel₀ (mul_ne_zero q0 B0) ?_
          linear_combination -p0
        rw [c1'] at p1
        have : ((∏ i ∈ range (p + 1), (2 + i) : ℕ) : K) = (∏ i ∈ range (p + 1), (p + 1 + 1 + i) : ℕ) :=
          mul_left_cancel₀ q0 (by linear_combination -p1)
        exact lt.ne (Nat.cast_injective this)
    obtain ⟨N, c, hN⟩ := ev
    by_cases hc : c = 1
    · right
      subst hc
      -- only the first entry is free
      refine fun n hn => ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine descend (P := fun m => x (m + 1) = 1) (N := N) (fun n hn => hN _ (by omega))
        (fun j hj => ?_) m
      have tail : ∀ n, 2 ≤ n → x (n + j) = 1 := fun n hn => by
        have := hj (n + j - 1) (by omega)
        rwa [show n + j - 1 + 1 = n + j by omega] at this
      have p := pert (x := fun n => x (n + j)) (u := fun _ => 1) tail
      have r := (hx.shift j) 0 1 le_rfl
      rw [b1 1 le_rfl, one_mul] at r
      simp only [zero_add, Nat.cast_id] at r
      rw [(p 1).2.2, (p (q + 1)).2.2, (p 1).1 q hq, tail (q + 1) (by omega),
        show (1 : ℕ) = 0 + 1 from rfl, dl_const, dl_const, ← add_assoc q 0 1, dl_const] at r
      have q0 : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have : (q : K) * (x (0 + 1 + j) - 1) = 0 := by push_cast at r; linear_combination -r
      have := (mul_eq_zero.mp this).resolve_left q0
      rw [show 0 + 1 + j = j + 1 by ring] at this
      exact sub_eq_zero.mp this
    · left
      refine ⟨c, descend hN fun j hj => ?_⟩
      have p := pert (x := fun n => x (n + j)) (u := fun _ => c) (fun n hn => hj _ (by omega))
      have r := (hx.shift j) 0 1 le_rfl
      rw [b1 1 le_rfl, one_mul] at r
      simp only [zero_add, Nat.cast_id] at r
      rw [(p 1).2.2, (p (q + 1)).2.2, (p 1).1 q hq, hj (q + 1 + j) (by omega), hj (1 + j) (by omega),
        show (1 : ℕ) = 0 + 1 from rfl, dl_const, dl_const, ← add_assoc q 0 1, dl_const] at r
      have : (1 - c) * (x j - c) = 0 := by
        simp only [zero_add] at r; linear_combination r
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hc)))
  · rintro (⟨c, h⟩ | h)
    · rw [funext h]; exact rel_const q _ c
    · intro n k hk
      rw [b1 k hk, one_mul]
      simp only [Nat.cast_id]
      have z : ∀ k m, 1 ≤ k → 1 ≤ m → dl k x m = 0 := fun k m hk hm => by
        obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rw [dl_congr (g := fun _ => 1) _ m fun i _ => h _ (by omega), dl_const]
      rw [z k (n + q) hk (by omega), h (n + (q + k)) (by omega)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have p := pert (x := x) (u := fun _ => 1) (fun n hn => h n (by omega))
        obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rw [(p (k + 1)).2.2, (p (q + (k + 1))).2.2, ← add_assoc q k 1, dl_const, dl_const, h 1 le_rfl]
        ring
      · rw [z k n hk hn, z (q + k) n (by omega) hn]; ring

end Action
