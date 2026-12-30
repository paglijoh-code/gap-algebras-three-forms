import Action.Asymp
import Chain.Finpoles

/-! # Interval places: the far residues are density sequences with integral parameter -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter Nat

variable {κ : Type*} [Field κ] [CharZero κ] {q : ℕ}

lemma _root_.Chain.LT.rf (a : κ) (m : ℕ) : LT (fun n : ℕ => Chain.rf ((n : κ) + a) m) m 1 := by
  induction m with
  | zero => simpa [Chain.rf] using LT.const (1 : κ)
  | succ m ih =>
    have := ih.mul (LT.lin (a + m))
    rw [mul_one] at this
    push_cast
    exact this.congr (Eventually.of_forall fun n => by rw [rf_succ, add_assoc])

lemma fac_rf (a m : ℕ) : (a ! : κ) * rf ((a : κ) + 1) m = ((a + m)! : κ) := by
  induction m with
  | zero => simp [rf]
  | succ m ih =>
    rw [rf_succ, ← mul_assoc, ih, ← add_assoc, Nat.factorial_succ]; push_cast; ring

/-- The polynomial of a finite block. -/
def gg (h : ℤ → κ) (s p m : ℕ) : κ :=
  ∑ i ∈ range (s + 1), (-1) ^ i * h i / ((p - i)! : κ) * rf ((m : κ) + (i + 1)) (s - i)

lemma LT_gg (h : ℤ → κ) (s p : ℕ) : LT (gg h s p) s (h 0 / (p ! : κ)) := by
  have rest : ∀ m ≤ s, LT (fun j : ℕ => ∑ i ∈ range m, (-1) ^ (i + 1) * h (i + 1 : ℕ) /
      ((p - (i + 1))! : κ) * rf ((j : κ) + ((i + 1 : ℕ) + 1)) (s - (i + 1))) s 0 := by
    intro m
    induction m with
    | zero => intro _; simpa using LT.zero' (LT.rf (0 : κ) s)
    | succ m ih =>
      intro hm
      have h1 := ((LT.rf (((m + 1 : ℕ) : κ) + 1) (s - (m + 1))).smul ((-1) ^ (m + 1) *
        h (m + 1 : ℕ) / ((p - (m + 1))! : κ))).mono (d' := (s : ℤ)) (by omega)
      have := (ih (by omega)).add h1
      rw [add_zero] at this
      exact this.congr (Eventually.of_forall fun j => by rw [sum_range_succ])
  have h0 := (LT.rf (1 : κ) s).smul (h 0 / (p ! : κ))
  have := (rest s le_rfl).add h0
  rw [zero_add, mul_one] at this
  refine this.congr (Eventually.of_forall fun j => ?_)
  rw [gg, sum_range_succ']
  simp

lemma dl_gg {h : ℤ → κ} {s : ℕ} (hneg : ∀ n < 0, h n = 0) (hpos : ∀ n : ℤ, s < n → h n = 0)
    (k m : ℕ) (hk : m + s ≤ k) :
    dl k h (-(m : ℤ)) * ((m + s)! : κ) = (-1) ^ m * (k ! : κ) * gg h s (k - m) m := by
  have e : dl k h (-(m : ℤ)) = ∑ i ∈ range (s + 1), (-1) ^ (m + i) * (k.choose (m + i) : κ) * h i := by
    rw [dl_eq_sum, show k + 1 = m + (k + 1 - m) by omega, sum_range_add, sum_eq_zero, zero_add]
    · have c : ∀ i : ℕ, -(m : ℤ) + ((m + i : ℕ) : ℤ) = i := fun i => by push_cast; ring
      simp only [c]
      exact (sum_subset (range_mono (by omega)) fun i _ hi => by
        rw [hpos _ (by simp at hi; omega), mul_zero]).symm
    · intro i hi
      rw [hneg _ (by simp at hi ⊢; omega), mul_zero]
  rw [e, gg, sum_mul, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ s := by simpa [Nat.lt_succ_iff] using hi
  have f1 : ((m + i)! : κ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f2 : ((k - m - i)! : κ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have f3 := fac_rf (κ := κ) (m + i) (s - i)
  rw [show m + i + (s - i) = m + s by omega] at f3
  rw [Nat.cast_choose κ (show m + i ≤ k by omega), ← f3, show k - (m + i) = k - m - i by omega]
  push_cast
  rw [add_assoc (m : κ) i 1, pow_add]
  field_simp

/-- `b k * rf (k+1) q` is `D k + D q (2-q)` up to order `-1`. -/
lemma LT_W (hq : 1 ≤ q) (N : ℕ) :
    LT (fun j : ℕ => wittRow κ q (N + (j + 1)) * rf (((N + (j + 1) : ℕ) : κ) + 1) q - rf (q : κ) q * j) 0
      (rf (q : κ) q * (N + 1 - q * (q - 2))) := by
  have h1 := (LT.rfi_sub ((N : κ) + 1 + q - 1) (N + 1 + 1) q).mul (LT.rf ((N : κ) + 1 + 1) q)
  have h2 := (((LT.lin ((N : κ) + 1)).mul h1).add
    (show LT (fun _ : ℕ => (N : κ) + 1) (1 + (-(q : ℤ) - 1 + q)) ((N : κ) + 1) from
      (show (1 + (-(q : ℤ) - 1 + q)) = 0 by ring) ▸ LT.const ((N : κ) + 1))).smul
    (rf (q : κ) q)
  have e : (1 + (-(q : ℤ) - 1 + q)) = 0 := by ring
  rw [e] at h2
  have c : rf (q : κ) q * (1 * (-((q : κ) * ((N : κ) + 1 + q - 1 - (N + 1 + 1))) * 1) + (N + 1)) =
      rf (q : κ) q * (N + 1 - q * (q - 2)) := by ring
  rw [c] at h2
  refine h2.congr ?_
  filter_upwards [ev_rf ((N : κ) + 1 + q - 1) q, ev_rf ((N : κ) + 1 + 1) q] with j a1 a2
  have w := witt_mul (K := κ) hq (N + (j + 1)) (by omega)
  have e1 : ((N + (j + 1) : ℕ) : κ) + q - 1 = j + (N + 1 + q - 1) := by push_cast; ring
  have e2 : ((N + (j + 1) : ℕ) : κ) + 1 = j + (N + 1 + 1) := by push_cast; ring
  rw [e1] at w
  rw [e2, ← eq_div_iff a1] at *
  rw [w]
  field_simp
  push_cast
  ring

/-- **Step 4.** -/
theorem interval_form (hq : 1 ≤ q) {h y : ℤ → κ} {s L M : ℕ} (h0 : h 0 ≠ 0)
    (hneg : ∀ n < 0, h n = 0) (hpos : ∀ n : ℤ, s < n → h n = 0)
    (hx : ∀ (n : ℤ) (k : ℕ), n ≤ -L → 1 ≤ k → M ≤ n + k →
      y n * dl k h (n + q) - dl k h n * y (n + (q + k : ℕ)) + wittRow κ q k * dl (q + k) h n = 0) :
    ∃ C, ∀ N : ℕ, s + M + q ≤ N → y N * rf ((N : κ) + 1 - q) q = rf (q : κ) q * N + C := by
  set D := rf (q : κ) q with hD
  let G : ℕ → κ := fun j => (-1) ^ q * y (-((j + 1 + q : ℕ) : ℤ)) * rf (((j + 1 + s : ℕ) : κ) + 1) q
  let u : ℕ → κ := fun N => y N * rf ((N : κ) + 1 - q) q - D * N
  have fac : ∀ N, (N ! : κ) ≠ 0 := fun N => by exact_mod_cast Nat.factorial_ne_zero _
  have main : ∀ N : ℕ, s + M + q ≤ N → LT (fun j => (G j + D * j) * gg h s N (j + 1)) s
      ((u N + (D * (q * (q - 2)) - D - D * q * s)) * (h 0 / (N ! : κ))) := by
    intro N hN
    have g1 := LT_gg h s N
    have g2 := LT_gg h s (N - q)
    have sh : ∀ {f : ℕ → κ} {c : κ} (t : ℕ), LT f s c → LT (fun j => f (j + t)) s c := by
      intro f c t hf
      have := hf.add (((hf.step t).mono (d' := (s : ℤ)) (by omega)).smul (-1))
      simpa using this
    have t1 := (sh (1 + q) g2).smul (y N)
    have t2 := (LT_W (κ := κ) hq N).mul (sh (1 + q) g1)
    have t3 := (LT.lin (0 : κ)).mul ((sh 1 g1).step q)
    rw [zero_add] at t2
    rw [show (1 : ℤ) + (s - 1) = s by ring] at t3
    have t := (t1.add (t2.smul (-1))).add (t3.smul D)
    have fr : (h 0 / ((N - q)! : κ)) = rf ((N : κ) + 1 - q) q * (h 0 / (N ! : κ)) := by
      have := fac_rf (κ := κ) (N - q) q
      rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega)] at this
      rw [← this, show (N : κ) - q + 1 = N + 1 - q by ring]
      have a := fac (N - q)
      have b : rf ((N : κ) + 1 - q) q ≠ 0 := by
        intro h; rw [show (N : κ) - q + 1 = N + 1 - q by ring, h, mul_zero] at this
        exact fac N this.symm
      field_simp
    have c : y N * (h 0 / ((N - q)! : κ)) + -1 * (D * (N + 1 - q * (q - 2)) * (h 0 / (N ! : κ))) +
        D * (1 * -((q : κ) * ((s : ℤ) : κ) * (h 0 / (N ! : κ)))) =
        (u N + (D * (q * (q - 2)) - D - D * q * s)) * (h 0 / (N ! : κ)) := by
      rw [fr]; simp only [u]; push_cast; ring
    rw [c] at t
    refine t.congr ?_
    filter_upwards [eventually_ge_atTop L] with j hj
    have r := hx (-((j + 1 + q : ℕ) : ℤ)) (N + (j + 1)) (by omega) (by omega) (by omega)
    rw [show -((j + 1 + q : ℕ) : ℤ) + q = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
      show -((j + 1 + q : ℕ) : ℤ) + ((q + (N + (j + 1)) : ℕ) : ℤ) = N by push_cast; ring] at r
    have d1 := dl_gg hneg hpos (N + (j + 1)) (j + 1) (by omega)
    have d2 := dl_gg hneg hpos (N + (j + 1)) (j + 1 + q) (by omega)
    have d3 := dl_gg hneg hpos (q + (N + (j + 1))) (j + 1 + q) (by omega)
    rw [show N + (j + 1) - (j + 1) = N by omega] at d1
    rw [show N + (j + 1) - (j + 1 + q) = N - q by omega] at d2
    rw [show q + (N + (j + 1)) - (j + 1 + q) = N by omega] at d3
    have f1 := fac_rf (κ := κ) (j + 1 + s) q
    have f2 := fac_rf (κ := κ) (N + (j + 1)) q
    rw [show j + 1 + s + q = j + 1 + q + s by ring] at f1
    rw [show N + (j + 1) + q = q + (N + (j + 1)) by ring] at f2
    have K0 := fac (N + (j + 1))
    have sg : ((-1 : κ) ^ (j + 1)) ≠ 0 := pow_ne_zero _ (by simp)
    have sq : ((-1 : κ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    have E : (-1) ^ (j + 1) * ((N + (j + 1))! : κ) * (y (-((j + 1 + q : ℕ) : ℤ)) *
          rf (((j + 1 + s : ℕ) : κ) + 1) q * gg h s N (j + 1) - (-1) ^ q * gg h s (N - q) (j + 1 + q) * y N
          + (-1) ^ q * (wittRow κ q (N + (j + 1)) * rf (((N + (j + 1) : ℕ) : κ) + 1) q) *
            gg h s N (j + 1 + q)) = 0 := by
      rw [← f2] at d3
      rw [pow_add _ (j + 1) q] at d2 d3
      linear_combination ((j + 1 + q + s)! : κ) * r - y (-((j + 1 + q : ℕ) : ℤ)) *
        dl (N + (j + 1)) h (-((j + 1 : ℕ) : ℤ)) * f1.symm
        - y (-((j + 1 + q : ℕ) : ℤ)) * rf (((j + 1 + s : ℕ) : κ) + 1) q * d1
        + y N * d2 - wittRow κ q (N + (j + 1)) * d3
    have E' := (mul_eq_zero.mp E).resolve_left (mul_ne_zero sg K0)
    simp only [G]
    rw [show j + (1 + q) = j + 1 + q by ring, show j + q + 1 = j + 1 + q by ring]
    linear_combination -(-1) ^ q * E' - (y N * gg h s (N - q) (j + 1 + q) -
      wittRow κ q (N + (j + 1)) * rf (((N + (j + 1) : ℕ) : κ) + 1) q * gg h s N (j + 1 + q)) * sq
  refine ⟨u (s + M + q), fun N hN => ?_⟩
  set N0 := s + M + q with hN0
  have : u N = u N0 := by
    have sh : ∀ {f : ℕ → κ} {c : κ} (t : ℕ), LT f s c → LT (fun j => f (j + t)) s c := by
      intro f c t hf
      have := hf.add (((hf.step t).mono (d' := (s : ℤ)) (by omega)).smul (-1))
      simpa using this
    have b1 := (main N hN).mul (sh 1 (LT_gg h s N0))
    have b2 := (main N0 le_rfl).mul (sh 1 (LT_gg h s N))
    have := b1.unique (b2.congr (Eventually.of_forall fun j => by ring))
    have p := fac N
    have p0 := fac N0
    field_simp at this
    linear_combination this
  simp only [u] at this ⊢
  linear_combination this

end Action
