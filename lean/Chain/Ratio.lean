import Chain.Commute

/-! # P3: commuting sequences with infinite support on a ray are constant or hypergeometric -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset

section Binom
variable {κ : Type*} [Field κ] [CharZero κ]

/-! ### Sequences without zeros -/

lemma alt_sum (m d : ℕ) : ∑ i ∈ range (d + 1), (-1 : κ) ^ i * ((m + 1).choose i : κ)
    = (-1) ^ d * (m.choose d : κ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' m d]; push_cast; ring

/-- `Δ^(d+2)` at the start of a sequence with one step at `0 → 1` and one at `d → d+1`. -/
lemma dl_two_steps {d n : ℕ} {f : ℕ → κ} {a b c : κ} (h0 : f n = a + b + c)
    (h1 : ∀ i, 1 ≤ i → i ≤ d → f (n + i) = b + c) (h2 : ∀ i, d < i → i ≤ d + 2 → f (n + i) = c) :
    dl (d + 2) f n = a + b * ((-1) ^ d * (d + 1)) := by
  have z : ∑ i ∈ range (d + 2 + 1), (-1 : κ) ^ i * ((d + 2).choose i : κ) = 0 := by
    rw [alt_sum (d + 1) (d + 2), Nat.choose_succ_self]; simp
  have e : ∀ i ∈ range (d + 2 + 1), (-1) ^ i * ((d + 2).choose i : κ) * f (n + (i : ℕ)) =
      (-1 : κ) ^ i * ((d + 2).choose i : κ) * c + (if i < d + 1 then
        (-1 : κ) ^ i * ((d + 2).choose i : κ) * b else 0) + (if i = 0 then a else 0) := by
    intro i hi
    rw [mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [h0]; ring
    · by_cases hid : i ≤ d
      · rw [h1 i hi0 hid]; simp [Nat.lt_succ_of_le hid, hi0.ne']; ring
      · rw [h2 i (by omega) (by omega)]; simp [hi0.ne', show ¬ i < d + 1 by omega]
  rw [dl_eq_sum]
  simp only [Nat.cast_id]
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← sum_mul, z, zero_mul, zero_add,
    ← sum_filter, sum_ite_eq' _ 0]
  have : (range (d + 2 + 1)).filter (· < d + 1) = range (d + 1) := by
    ext i; simp; omega
  rw [this, ← sum_mul, alt_sum (d + 1) d, Nat.choose_succ_self_right]
  simp; ring

theorem commuting_ray {q : ℕ} (hq : 2 ≤ q) (y : ℕ → κ)
    (hy : Rel q 0 y) (hinf : ∀ N, ∃ n ≥ N, y n ≠ 0) :
    ∃ N, (∃ C ≠ 0, ∀ n ≥ N, y n = C) ∨
      ∃ a C, C ≠ 0 ∧ ∀ n ≥ N, (n : κ) + a ≠ 0 ∧ y n * rf ((n : κ) + a) q = C := by
  have nz := no_zeros hq hy hinf
  let t : ℕ → κ := fun n => 1 - y (n + 1) / y n
  have t1 : ∀ n, y (n + 1) = y n * (1 - t n) := fun n => by
    have := nz n
    simp only [t]; field_simp; ring
  have t2 : ∀ n, y (n + q) = y (n + q + 1) * (1 + t n) := fun n => by
    have e := hy n 1 le_rfl
    simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero, dl_one] at e
    rw [← add_assoc, t1 n] at e
    exact mul_left_cancel₀ (nz n) (by linear_combination e)
  have t3 : ∀ n, t n * t (n + 1) - 2 * (t n * t (n + 2)) + t (n + 1) * t (n + 2) = 0 := by
    intro n
    have e := hy n 3 (by norm_num)
    simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero, dl_succ, dl_zero] at e
    have a1 := t1 n
    have a2 := t1 (n + 1)
    have a3 := t1 (n + 2)
    have b1 := t2 n
    have b2 := t2 (n + 1)
    have b3 := t2 (n + 2)
    rw [show n + 1 + q = n + q + 1 by ring] at b2
    rw [show n + 2 + q = n + q + 1 + 1 by ring] at b3
    rw [show n + (q + 3) = n + q + 1 + 1 + 1 by ring] at e
    rw [show n + 2 + 1 = n + 1 + 1 + 1 by ring, show n + 2 = n + 1 + 1 by ring] at a3
    rw [show n + 2 = n + 1 + 1 by ring] at b3 ⊢
    have := mul_ne_zero (nz n) (nz (n + q + 1 + 1 + 1))
    refine mul_left_cancel₀ this ?_
    rw [a3, a2, a1, b1, b2, b3] at e
    linear_combination -e
  have t4 : ∀ n, t (n + q) * (1 + t n) = t n := fun n => by
    have a := t2 n
    have b := t1 (n + q)
    have c := nz (n + q)
    refine mul_left_cancel₀ c ?_
    rw [b] at a
    linear_combination a
  by_cases hev : ∃ N, ∀ n ≥ N, t n = 0
  · obtain ⟨N, hN⟩ := hev
    refine ⟨N, Or.inl ⟨y N, nz N, fun n hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [t1, hN n hn, ih]; ring
  push Not at hev
  -- two consecutive nonzero `t`
  have two : ∃ n, t n ≠ 0 ∧ t (n + 1) ≠ 0 := by
    classical
    by_contra hno
    push Not at hno
    obtain ⟨n, -, hn⟩ := hev 0
    have ex : ∃ d, 1 ≤ d ∧ t (n + d) ≠ 0 := by
      obtain ⟨m, a, b⟩ := hev (n + 1)
      exact ⟨m - n, by omega, by rwa [show n + (m - n) = m by omega]⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec ex
    have h3 : ∀ i, 1 ≤ i → i < Nat.find ex → t (n + i) = 0 := fun i a b => by
      by_contra hne; exact Nat.find_min ex b ⟨a, hne⟩
    generalize Nat.find ex = d at h1 h2 h3
    have h4 := hno _ h2
    have e := hy n (d + 2) (by omega)
    simp only [Pi.zero_apply, zero_mul, add_zero] at e
    have f1 : ∀ i, 1 ≤ i → i ≤ d → y (n + i) = y n * (1 - t n) := by
      intro i h1 h2
      induction i, h1 using Nat.le_induction with
      | base => exact t1 n
      | succ i hi ih => rw [← add_assoc, t1, ih (by omega), h3 i hi (by omega)]; ring
    have f2 : ∀ i, d < i → i ≤ d + 2 → y (n + i) = y n * (1 - t n) * (1 - t (n + d)) := by
      intro i a b
      have g1 : y (n + (d + 1)) = y n * (1 - t n) * (1 - t (n + d)) := by
        rw [← add_assoc, t1, f1 d h1 le_rfl]
      obtain rfl | rfl : i = d + 1 ∨ i = d + 2 := by omega
      · exact g1
      · rw [show n + (d + 2) = n + d + 1 + 1 by ring, t1, h4]
        rw [← add_assoc] at g1; rw [g1]; ring
    set Y := y (n + (q + (d + 2))) with hY
    have g2 : ∀ i, d < i → i ≤ d + 2 → y (n + q + i) = Y := by
      intro i a b
      obtain rfl | rfl : i = d + 1 ∨ i = d + 2 := by omega
      · have := t2 (n + d + 1)
        rw [h4, add_zero, mul_one] at this
        rw [show n + q + (d + 1) = n + d + 1 + q by ring, this, hY]; congr 1; ring
      · rw [hY]; congr 1; ring
    have g1 : ∀ j, j < d → y (n + q + (d - j)) = Y * (1 + t (n + d)) := by
      intro j hj
      induction j with
      | zero =>
        have := t2 (n + d)
        rw [show n + d + q + 1 = n + q + (d + 1) by ring, g2 (d + 1) (by omega) (by omega)] at this
        rw [← this]; congr 1; simp; ring
      | succ j ih =>
        have := t2 (n + (d - (j + 1)))
        rw [h3 _ (by omega) (by omega), add_zero, mul_one] at this
        rw [← ih (by omega), show n + q + (d - (j + 1)) = n + (d - (j + 1)) + q by ring, this]
        congr 1; omega
    have g0 : y (n + q) = Y * (1 + t (n + d)) * (1 + t n) := by
      rw [t2 n, ← g1 (d - 1) (by omega)]; congr 3; omega
    have k1 := dl_two_steps (d := d) (n := n) (f := y) (a := y n * t n)
      (b := y n * (1 - t n) * t (n + d)) (c := y n * (1 - t n) * (1 - t (n + d))) (by ring)
      (fun i a b => by rw [f1 i a b]; ring) f2
    have k2 := dl_two_steps (d := d) (n := n + q) (f := y) (a := Y * (1 + t (n + d)) * t n)
      (b := Y * t (n + d)) (c := Y) (by rw [g0]; ring)
      (fun i a b => by
        have := g1 (d - i) (by omega)
        rw [show d - (d - i) = i by omega] at this
        rw [this]; ring) g2
    simp only [Nat.cast_id] at e
    rw [k1, k2] at e
    have hYn : Y ≠ 0 := nz _
    have fac : (y n * Y * (t n * t (n + d))) * (1 + (-1) ^ d * (d + 1)) = 0 := by
      linear_combination e
    have hsgn : (1 : κ) + (-1) ^ d * (d + 1) ≠ 0 := by
      rcases Nat.even_or_odd d with hd | hd
      · rw [hd.neg_one_pow, one_mul]; exact_mod_cast (by omega : 1 + (d + 1) ≠ 0)
      · rw [hd.neg_one_pow]
        have : (d : κ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        intro h; apply this; linear_combination -h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (nz n) hYn) (mul_ne_zero hn h2)) hsgn fac
  obtain ⟨N, hN0, hN1⟩ := two
  have all : ∀ n, N ≤ n → t n ≠ 0 ∧ t (n + 1) ≠ 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨hN0, hN1⟩
    | succ n hn ih =>
      refine ⟨ih.2, fun h0 => ?_⟩
      have := t3 n
      rw [show n + 2 = n + 1 + 1 from rfl, h0] at this
      exact mul_ne_zero ih.1 ih.2 (by linear_combination this)
  -- `1/t` is affine
  have aff : ∀ n, N ≤ n → (t (n + 1 + 1))⁻¹ = 2 * (t (n + 1))⁻¹ - (t n)⁻¹ := by
    intro n hn
    have a := (all n hn).1
    have b := (all n hn).2
    have c := (all (n + 1) (by omega)).2
    have := t3 n
    rw [show n + 2 = n + 1 + 1 from rfl] at this
    field_simp
    linear_combination this
  set δ := (t (N + 1))⁻¹ - (t N)⁻¹ with hδ
  have lin : ∀ i : ℕ, (t (N + i))⁻¹ = (t N)⁻¹ + i * δ ∧
      (t (N + i + 1))⁻¹ = (t N)⁻¹ + (i + 1) * δ := by
    intro i
    induction i with
    | zero => exact ⟨by simp, by simp [hδ]⟩
    | succ i ih =>
      refine ⟨by rw [← add_assoc, ih.2]; push_cast; ring, ?_⟩
      rw [← add_assoc, aff _ (by omega), ih.1, ih.2]; push_cast; ring
  have hqδ : (q : κ) * δ = 1 := by
    have a := (lin q).1
    have b := t4 N
    have c := (all (N + q) (by omega)).1
    have : (t (N + q))⁻¹ = (t N)⁻¹ + 1 := by
      have hN0 := hN0
      field_simp; linear_combination -b
    rw [this] at a; linear_combination -a
  have hq0 : (q : κ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  -- the shift parameter
  set a : κ := q * (t N)⁻¹ - q - N with ha
  have tn : ∀ n, N ≤ n → t n * ((n : κ) + a + q) = q := by
    intro n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 := (lin i).1
    have h2 := (all _ hn).1
    have : ((N + i : ℕ) : κ) + a + q = q * (t (N + i))⁻¹ := by
      rw [h1, ha]; push_cast; linear_combination -(i : κ) * hqδ
    rw [this]; field_simp
  have st : ∀ n, N ≤ n → y (n + 1) * ((n : κ) + a + q) = y n * (n + a) := by
    intro n hn; rw [t1]; linear_combination -y n * tn n hn
  have na : ∀ n, N ≤ n → (n : κ) + a + q ≠ 0 := fun n hn h => by
    have := tn n hn; rw [h, mul_zero] at this; exact hq0 this.symm
  have nb : ∀ n, N ≤ n → (n : κ) + a ≠ 0 := fun n hn h => by
    have e := st n hn
    have e0 : y n * ((n : κ) + a) = 0 := by rw [h, mul_zero]
    exact mul_ne_zero (nz _) (na n hn) (e.trans e0)
  have rfs : ∀ z : κ, z * rf (z + 1) q = rf z q * (z + q) := by
    intro z
    rw [rf, rf, ← prod_range_succ (fun i : ℕ => z + (i : κ)) q, prod_range_succ']
    rw [mul_comm]; congr 1
    · exact prod_congr rfl fun i _ => by push_cast; ring
    · simp
  refine ⟨N, Or.inr ⟨a, y N * rf ((N : κ) + a) q, mul_ne_zero (nz N) ?_, fun n hn =>
    ⟨nb n hn, ?_⟩⟩⟩
  · rw [rf, prod_ne_zero_iff]
    intro i _
    have := nb (N + i) (by omega)
    push_cast at this
    intro h; apply this; linear_combination h
  · induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih]
      refine mul_left_cancel₀ (nb n hn) ?_
      have h1 := rfs ((n : κ) + a)
      have h2 := st n hn
      rw [show ((n + 1 : ℕ) : κ) + a = n + a + 1 by push_cast; ring]
      linear_combination y (n + 1) * h1 + rf ((n : κ) + a) q * h2

end Binom
end Chain
