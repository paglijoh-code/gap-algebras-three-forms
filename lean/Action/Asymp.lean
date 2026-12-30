import Action.Basic

/-! # Asymptotics of the factors of the density sequences -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Rational tail. -/
def Rt (f : ℕ → K) : Prop := ∃ d c, LT f d c

lemma _root_.Chain.LT.zero' {f : ℕ → K} {d : ℤ} {c : K} (h : LT f d c) : LT (fun _ : ℕ => (0 : K)) d 0 := by
  simpa using h.smul 0

lemma _root_.Chain.LT.of_le {f : ℕ → K} {d d' : ℤ} {c : K} (h : LT f d c) (hd : d ≤ d') : ∃ c', LT f d' c' := by
  rcases hd.eq_or_lt with rfl | hd
  · exact ⟨c, h⟩
  · exact ⟨0, h.mono hd⟩

lemma Rt.add {f g : ℕ → K} (hf : Rt f) (hg : Rt g) : Rt (fun n => f n + g n) := by
  obtain ⟨d, c, h⟩ := hf
  obtain ⟨d', c', h'⟩ := hg
  obtain ⟨_, h⟩ := h.of_le (le_max_left d d')
  obtain ⟨_, h'⟩ := h'.of_le (le_max_right d d')
  exact ⟨_, _, h.add h'⟩

lemma Rt.mul {f g : ℕ → K} (hf : Rt f) (hg : Rt g) : Rt (fun n => f n * g n) := by
  obtain ⟨d, c, h⟩ := hf
  obtain ⟨d', c', h'⟩ := hg
  exact ⟨_, _, h.mul h'⟩

lemma Rt.smul (a : K) {f : ℕ → K} (hf : Rt f) : Rt (fun n => a * f n) :=
  Rt.mul ⟨_, _, LT.const a⟩ hf

lemma Rt.shift {f : ℕ → K} (hf : Rt f) (s : ℕ) : Rt (fun n => f (n + s)) := by
  obtain ⟨d, c, h⟩ := hf
  have := Rt.add ⟨_, _, h⟩ (Rt.smul (-1) ⟨_, _, h.step s⟩)
  simpa using this

lemma Rt.sum {f : ℕ → ℕ → K} (m : ℕ) (h : ∀ i, Rt (f i)) :
    Rt (fun n => ∑ i ∈ range m, f i n) := by
  induction m with
  | zero => exact ⟨0, 0, by simpa using LT.const (0 : K)⟩
  | succ m ih => simp only [sum_range_succ]; exact ih.add (h m)

/-- A quotient of rational tails is zero or has a leading term. -/
lemma lead_of_div {f g h : ℕ → K} {d : ℤ} {c : K} (hf : Rt f) (hg : LT g d c) (hc : c ≠ 0)
    (e : ∀ᶠ n in atTop, h n * g n = f n) :
    (∀ᶠ n in atTop, h n = 0) ∨ ∃ d c, c ≠ 0 ∧ LT h d c := by
  obtain ⟨d1, c1, P, Q, m, e', -, hQ, -, -, -, h6⟩ := hf
  obtain ⟨P', Q', m', e'', -, hQ', -, -, h5', h6'⟩ := hg
  have hP' : P' ≠ 0 := by rintro rfl; exact hc (by simpa using h5'.symm)
  refine LT.exists (P := P * Q') (Q := P' * Q) (mul_ne_zero hP' hQ.ne_zero) ?_
  filter_upwards [e, h6, h6'] with n a b c
  rw [eval_mul, eval_mul, ← b, ← c, ← a]; ring

lemma lead {h : ℕ → K} (hf : Rt h) :
    (∀ᶠ n in atTop, h n = 0) ∨ ∃ d c, c ≠ 0 ∧ LT h d c :=
  lead_of_div hf (LT.const 1) one_ne_zero (by simp)

lemma _root_.Chain.LT.lin (a : K) : LT (fun n : ℕ => (n : K) + a) 1 1 :=
  ⟨Polynomial.X + C a, 1, 0, 1, by simp, monic_one, by simp, by compute_degree, by simp [coeff_X],
    by simp⟩

lemma _root_.Chain.LT.inv (a : K) : LT (fun n : ℕ => ((n : K) + a)⁻¹) (-1) 1 := by
  refine ⟨1, Polynomial.X + C a, 1, 0, by simp, monic_X_add_C a, natDegree_X_add_C a, by simp, by simp, ?_⟩
  filter_upwards [ev_ne (X_add_C_ne_zero a)] with n hn
  simp only [eval_add, eval_X, eval_C, eval_one] at hn ⊢
  exact inv_mul_cancel₀ hn

lemma _root_.Chain.LT.rfi (a : K) (m : ℕ) : LT (fun n : ℕ => (rf ((n : K) + a) m)⁻¹) (-m) 1 := by
  induction m with
  | zero => simpa [rf] using LT.const (1 : K)
  | succ m ih =>
    have := ih.mul (LT.inv (a + m))
    convert this using 1
    · funext n; rw [rf_succ, mul_inv, add_assoc]
    · push_cast; ring
    · ring

lemma ev_rf (a : K) (m : ℕ) : ∀ᶠ n : ℕ in atTop, rf ((n : K) + a) m ≠ 0 := by
  have : rf (Polynomial.X + C a) m ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
    have := X_add_C_ne_zero (a + i)
    simpa [add_assoc] using this
  filter_upwards [ev_ne this] with n hn
  simpa [rf, eval_prod] using hn

/-- Second-order comparison of `1/rf`. -/
lemma _root_.Chain.LT.rfi_sub (a a' : K) (m : ℕ) :
    LT (fun n : ℕ => (rf ((n : K) + a) m)⁻¹ - (rf ((n : K) + a') m)⁻¹) (-m - 1)
      (-(m * (a - a'))) := by
  induction m with
  | zero => simpa [rf] using LT.zero' (LT.inv (0 : K))
  | succ m ih =>
    have h1 := ih.mul (LT.inv (a + m))
    have h2 := ((LT.rfi a' m).mul ((LT.inv (a + m)).mul (LT.inv (a' + m)))).smul (-(a - a'))
    have e : (-(m : ℤ) - 1 + -1) = -m + (-1 + -1) := by ring
    rw [e] at h1
    have h3 := h1.add h2
    have h4 := h3.congr (g := fun n : ℕ => (rf ((n : K) + a) (m + 1))⁻¹ -
      (rf ((n : K) + a') (m + 1))⁻¹) (by
      filter_upwards [ev_rf (a + m) 1, ev_rf (a' + m) 1] with n u v
      rw [rf_one] at u v
      rw [rf_succ, rf_succ, mul_inv, mul_inv, add_assoc _ a, add_assoc _ a']
      field_simp
      ring)
    convert h4 using 1
    · push_cast; ring
    · push_cast; ring

/-- Difference of two sequences `(k+μ)/rf (k+a) q`. -/
lemma _root_.Chain.LT.ratio_sub (a a' μ μ' : K) (q : ℕ) :
    LT (fun n : ℕ => ((n : K) + μ) / rf ((n : K) + a) q - ((n : K) + μ') / rf ((n : K) + a') q)
      (-q) (μ - μ' - q * (a - a')) := by
  have h1 := (LT.lin μ).mul (LT.rfi_sub a a' q)
  have h2 := (LT.rfi a' q).smul (μ - μ')
  rw [show (1 : ℤ) + (-q - 1) = -q by ring] at h1
  have h3 := h1.add h2
  convert h3 using 1
  · funext n; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  · ring

lemma _root_.Chain.LT.ratio (a μ : K) (q : ℕ) :
    LT (fun n : ℕ => ((n : K) + μ) / rf ((n : K) + a) q) (1 - q) 1 := by
  have h1 := (LT.lin μ).mul (LT.rfi a q)
  simpa [div_eq_mul_inv, sub_eq_add_neg] using h1

end Action
