import Action.Asymp

/-! # Leftward extension of a density tail

A Witt action on a ray that agrees with a density sequence from some place on agrees with it
everywhere, except possibly at the first entry when `(a, λ)` is `(1,1)` or `(2,2)`. -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter

variable {K : Type*} [Field K] [CharZero K] {q : ℕ}

lemma D_ne (hq : 2 ≤ q) : rf (q : K) q ≠ 0 := rf_ne (by omega)

lemma qsub_ne (hq : 2 ≤ q) : (q : K) - 1 ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))

/-- The coefficient of `k^(-q)` in `u_{q+k} - b_k`. -/
lemma LT_u (t l : K) : LT (fun k : ℕ => X q (t + ((q + k : ℕ) : K)) l - wittRow K q k) (-q)
    (rf (q : K) q * ((q - 1) * (l - t))) := by
  have h := (LT.ratio_sub (t + q) ((q : K) - 1) (t + q + (q - 1) * l) 0 q).smul (rf (q : K) q)
  convert h using 1
  · funext k
    rw [X, wittRow]
    push_cast
    rw [show t + ((q : K) + k) = k + (t + q) by ring, add_sub_assoc]
    ring
  · ring

/-- The coefficient of the first altered entry. -/
def CC (q : ℕ) (t l : K) (k : ℕ) : K :=
  dl k (fun i : ℕ => X q (t + i) l) q - X q (t + ((q + k : ℕ) : K)) l + wittRow K q k

lemma pert {x u : ℕ → K} (h : ∀ n, 2 ≤ n → x n = u n) (k : ℕ) :
    (∀ n, 2 ≤ n → dl k x n = dl k u n) ∧ dl k x 1 = dl k u 1 + (x 1 - u 1) ∧
      dl k x 0 = dl k u 0 + (x 0 - u 0) - k * (x 1 - u 1) := by
  induction k with
  | zero => exact ⟨h, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · rw [dl_succ, dl_succ, a n hn, a (n + 1) (by omega)]
    · rw [dl_succ, dl_succ, b, a (1 + 1) le_rfl]; ring
    · rw [dl_succ, dl_succ, c, zero_add, b]; push_cast; ring

lemma pert_eq (hq : 2 ≤ q) {x : ℕ → K} {t l : K} (hx : Rel q (wittRow K q) x)
    (ht : ∀ i : ℕ, t + i ≠ 0) (h : ∀ n : ℕ, 2 ≤ n → x n = X q (t + n) l) (k : ℕ) (hk : 1 ≤ k) :
    (x 0 - X q t l) * CC q t l k + (x 1 - X q (t + 1) l) *
      (k * X q (t + ((q + k : ℕ) : K)) l - (q + k) * wittRow K q k) = 0 := by
  have hu := rel_X (K := K) (by omega : 1 ≤ q) l ht 0 k hk
  have hx := hx 0 k hk
  obtain ⟨a, -, c⟩ := pert (u := fun i : ℕ => X q (t + i) l) h k
  obtain ⟨-, -, c'⟩ := pert (u := fun i : ℕ => X q (t + i) l) h (q + k)
  simp only [Nat.cast_id, zero_add] at hu hx
  rw [a q hq, c, c', h (q + k) (by omega)] at hx
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hx hu
  rw [CC]
  push_cast at hx hu ⊢
  linear_combination hx - hu

lemma B_ineq {q : ℕ} (hq : 2 ≤ q) (H : ℕ) (hH : 1 ≤ H) :
    rf (q : ℤ) q * (q * H ^ 2 + (q + 2) * H + 2 * q) ≤ rf ((H : ℤ) + q) (q + 1) ∧
    (3 ≤ H → rf (q : ℤ) q * (q * H ^ 2 + (q + 2) * H + 2 * q) < rf ((H : ℤ) + q) (q + 1)) := by
  have D0 : 0 < rf (q : ℤ) q := prod_pos fun i _ => by positivity
  have st : ∀ H : ℕ, rf (((H + 1 : ℕ) : ℤ) + q) (q + 1) * (H + q) =
      rf ((H : ℤ) + q) (q + 1) * (H + 2 * q + 1) := fun H => by
    have a := rf_succ ((H : ℤ) + q) (q + 1)
    have b := rf_succ' ((H : ℤ) + q) (q + 1)
    rw [show (((H + 1 : ℕ) : ℤ) + q) = H + q + 1 by push_cast; ring]
    push_cast at a b
    linear_combination a - b
  induction H, hH using Nat.le_induction with
  | base =>
    have a := st 0
    have b := rf_succ (q : ℤ) q
    simp only [Nat.cast_zero, zero_add] at a
    rw [b] at a
    refine ⟨le_of_eq ?_, by omega⟩
    have : (q : ℤ) ≠ 0 := by omega
    apply mul_right_cancel₀ this
    rw [a]; push_cast; ring
  | succ H hH ih =>
    have s := st H
    have p : (0 : ℤ) < H + q := by omega
    have h1 := mul_le_mul_of_nonneg_right ih.1 (by positivity : (0 : ℤ) ≤ H + 2 * q + 1)
    have id : (q * (H : ℤ) ^ 2 + (q + 2) * H + 2 * q) * (H + 2 * q + 1) =
      (q * ((H + 1 : ℕ) : ℤ) ^ 2 + (q + 2) * ((H + 1 : ℕ) : ℤ) + 2 * q) * (H + q) +
        q * (q - 1) * H * (H - 1) := by push_cast; ring
    have q1 : (0 : ℤ) < q * (q - 1) := mul_pos (by omega) (by omega)
    have H0 : (0 : ℤ) ≤ H * (H - 1) := mul_nonneg (by omega) (by omega)
    constructor
    · refine le_of_mul_le_mul_right ?_ p
      rw [s]
      refine le_trans ?_ h1
      rw [mul_assoc _ _ ((H : ℤ) + 2 * q + 1), id, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ D0.le
      have := mul_nonneg q1.le H0
      rw [← mul_assoc] at this
      linarith
    · intro h3
      refine lt_of_mul_lt_mul_right ?_ p.le
      rw [s]
      refine lt_of_lt_of_le ?_ h1
      rw [mul_assoc _ _ ((H : ℤ) + 2 * q + 1), id, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ D0
      have H1 : (0 : ℤ) < H * (H - 1) := mul_pos (by omega) (by omega)
      have := mul_pos q1 H1
      rw [← mul_assoc] at this
      linarith

lemma rf_int (z : ℤ) (m : ℕ) : ((rf z m : ℤ) : K) = rf (z : K) m := by
  simp [rf]

/-- Both signs of the first-order identity at `k = 1`, `a = λ = H`. -/
lemma CC_one (hq : 2 ≤ q) {H : ℕ} (hH : 1 ≤ H) (h : CC q (H : K) H 1 = 0) : H = 1 ∨ H = 2 := by
  have ne : ∀ m n : ℕ, 1 ≤ m → (m : K) + n ≠ 0 := fun m n hm => by
    exact_mod_cast (by omega : m + n ≠ 0)
  have r1 : rf ((H : K) + q) q ≠ 0 := by
    have := rf_ne_of (K := K) (z := ((H + q : ℕ) : K)) (fun i => ne _ i (by omega)) q
    simpa using this
  have r2 : rf ((H : K) + q + 1) q ≠ 0 := by
    have := rf_ne_of (K := K) (z := ((H + q + 1 : ℕ) : K)) (fun i => ne _ i (by omega)) q
    simpa using this
  have a := rf_succ ((H : K) + q) q
  have b := rf_succ' ((H : K) + q) q
  rw [CC, dl_one, wittRow_one (by omega), X, X] at h
  push_cast at h
  rw [← add_assoc] at h
  have key : rf ((H : K) + q) (q + 1) = rf (q : K) q * (q * H ^ 2 + (q + 2) * H + 2 * q) := by
    set A := rf ((H : K) + q) q
    set B := rf ((H : K) + q + 1) q
    set D := rf (q : K) q
    set R := rf ((H : K) + q) (q + 1)
    have h' : D * (H + q + (q - 1) * H) * B - 2 * D * (H + q + 1 + (q - 1) * H) * A + A * B = 0 := by
      field_simp at h
      linear_combination h
    have AB : A * B ≠ 0 := mul_ne_zero r1 r2
    have p : (H : K) + q ≠ 0 := by exact_mod_cast (by omega : H + q ≠ 0)
    apply mul_right_cancel₀ (mul_ne_zero AB p)
    linear_combination (H + q) * R * h' + (D * (H + q + (q - 1) * H) * B * (H + q)
      - 2 * D * (H + q + 1 + (q - 1) * H) * A * (H + q)) * (-1) * a * 0
      - D * (H + q + (q - 1) * H) * B * (H + q) * a
      + 2 * D * (H + q + 1 + (q - 1) * H) * A * (H + q) * b
  by_contra hne
  have := (B_ineq hq H hH).2 (by omega)
  apply this.ne
  have c : (((rf (q : ℤ) q * (q * H ^ 2 + (q + 2) * H + 2 * q) : ℤ)) : K) =
      ((rf ((H : ℤ) + q) (q + 1) : ℤ) : K) := by
    rw [Int.cast_mul, rf_int, rf_int]; push_cast; rw [key]
  exact_mod_cast c

/-- If the first entry can be altered then `(a, λ)` is `(1,1)` or `(2,2)`. -/
lemma special (hq : 2 ≤ q) {t l : K} (ht : ∀ i : ℕ, t + i ≠ 0) (hl : l ≠ 0)
    (h : ∀ k, 1 ≤ k → CC q t l k = 0) : (t = 1 ∧ l = 1) ∨ (t = 2 ∧ l = 2) := by
  have D0 := D_ne (K := K) hq
  have q1 := qsub_ne (K := K) hq
  have htq : ∀ i : ℕ, t + q + i ≠ 0 := fun i => by
    have := ht (q + i); push_cast at this; rwa [← add_assoc] at this
  let f : ℕ → K := fun k => rf ((q : K) - 1) k / rf (t + q) (q + k)
  have f0 : ∀ k, f k ≠ 0 := fun k => div_ne_zero
    (rf_ne_of (fun i => by
      have : ((q - 1 + i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rwa [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at this) k) (rf_ne_of htq _)
  have hg : LT (fun k : ℕ => (rf (q : K) q * l) * ((k : K) + (t + q + (q - 1) * l) / l)) 1
      ((rf (q : K) q * l) * 1) := (LT.lin _).smul _
  have e : ∀ k, 1 ≤ k → f k * ((rf (q : K) q * l) * ((k : K) + (t + q + (q - 1) * l) / l)) =
      X q (t + ((q + k : ℕ) : K)) l - wittRow K q k := fun k hk => by
    have h1 := h k hk
    have h2 := dl_X (q := q) (l := l) ht k q
    have h3 := rf_ne_of htq (q + k)
    rw [CC, eq_div_of_mul_eq h3 h2] at h1
    have : (rf (q : K) q * l) * ((k : K) + (t + q + (q - 1) * l) / l) =
        rf (q : K) q * (t + q + (q + k - 1) * l) := by field_simp; ring
    rw [this]
    simp only [f]
    linear_combination h1
  have ev : ∀ᶠ k in atTop, f k * ((rf (q : K) q * l) * ((k : K) + (t + q + (q - 1) * l) / l)) =
      X q (t + ((q + k : ℕ) : K)) l - wittRow K q k :=
    eventually_atTop.mpr ⟨1, e⟩
  rcases lead_of_div ⟨_, _, LT_u t l⟩ hg (by simp [D0, hl]) ev with hz | ⟨d, c, hc, hf⟩
  · obtain ⟨k, hk⟩ := hz.exists
    exact absurd hk (f0 k)
  have s1 := (hf.step 1).mul (LT.lin (t + 2 * q))
  have s2 := hf.smul (t + q + 1)
  rw [sub_add_cancel] at s1
  have s3 := s1.unique (s2.congr (.of_forall fun k => by
    have a := rf_succ ((q : K) - 1) k
    have b := rf_succ (t + q) (q + k)
    have b1 := rf_ne_of htq (q + k)
    have b2 : t + q + ((q + k : ℕ) : K) ≠ 0 := htq _
    simp only [f]
    rw [a, ← add_assoc q k 1, b]
    push_cast at b2 ⊢
    field_simp
    ring))
  have td : t = ((-d - q - 1 : ℤ) : K) := by
    apply mul_right_cancel₀ hc
    push_cast at s3 ⊢
    linear_combination -s3
  obtain ⟨H, hH, hH1⟩ : ∃ H : ℕ, t = H ∧ 1 ≤ H := by
    have : 1 ≤ -d - q - 1 := by
      by_contra hlt
      apply ht (-(-d - q - 1)).toNat
      have e : (((-(-d - q - 1)).toNat : ℕ) : ℤ) = -(-d - q - 1) := Int.toNat_of_nonneg (by omega)
      rw [td, ← Int.cast_natCast (R := K), e, ← Int.cast_add]; simp
    have e : (((-d - q - 1).toNat : ℕ) : ℤ) = -d - q - 1 := Int.toNat_of_nonneg (by omega)
    exact ⟨(-d - q - 1).toNat, by rw [td, ← Int.cast_natCast (R := K), e], by omega⟩
  have dH : d + 1 = -(H : ℤ) - q := by
    rw [hH, ← Int.cast_natCast, Int.cast_inj] at td; omega
  have o1 := (hf.mul hg).congr ev
  rw [dH] at o1
  have o2 := (o1.mono (d' := -q) (by omega)).unique (LT_u t l)
  have lt : l = t := by
    have := (mul_eq_zero.mp o2.symm).resolve_left D0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left q1)
  subst hH; subst lt
  rcases CC_one hq hH1 (h 1 le_rfl) with rfl | rfl
  · left; simp
  · right; simp

/-- No alteration at `(2,2)` survives a further step. -/
lemma no_two (hq : 2 ≤ q) {δ η : K} (h : ∀ k, 1 ≤ k → δ * CC q (1 : K) 2 k +
    η * (k * X q (1 + ((q + k : ℕ) : K)) 2 - (q + k) * wittRow K q k) = 0) : δ = 0 ∧ η = 0 := by
  have D0 := D_ne (K := K) hq
  have q1 := qsub_ne (K := K) hq
  have q0 : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have p : ∀ n : ℕ, (q : K) - 1 + n ≠ 0 := fun i => by
    have : ((q - 1 + i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at this
  have p1 : ∀ n : ℕ, (1 : K) + n ≠ 0 := fun i => by
    exact_mod_cast (by omega : 1 + i ≠ 0)
  have p2 : ∀ n : ℕ, (1 : K) + q + n ≠ 0 := fun i => by
    exact_mod_cast (by omega : 1 + q + i ≠ 0)
  have hC : LT (CC q (1 : K) 2) (-q) (-(rf (q : K) q * (q - 1))) := by
    have h1 := ((LT.rfi ((q : K) - 1) (q + 2)).mul (LT.lin ((1 + q + (q - 1) * 2) / 2 : K))).smul
      (rf (q : K) q * 2 * ((q - 1) * q))
    have h2 := (h1.mono (d' := -q) (by push_cast; omega)).add ((LT_u (q := q) (1 : K) 2).smul (-1))
    convert h2 using 1
    · funext k
      have a := dl_X (K := K) (q := q) (l := 2) p1 k q
      have b := rf_add ((q : K) - 1) k (q + 2)
      have c := rf_add ((q : K) - 1) 2 (q + k)
      have two : rf ((q : K) - 1) 2 = (q - 1) * q := by simp [rf, prod_range_succ]
      rw [show 2 + (q + k) = k + (q + 2) by ring, b, two,
        show (q : K) - 1 + (2 : ℕ) = 1 + q by push_cast; ring] at c
      have n1 := rf_ne_of p2 (q + k)
      have n2 : rf ((k : K) + (q - 1)) (q + 2) ≠ 0 := rf_ne_of (fun i => by
        have := p (k + i); push_cast at this
        rwa [show (k : K) + (q - 1) + i = q - 1 + (k + i) by ring]) _
      rw [show (q : K) - 1 + k = k + (q - 1) by ring] at c
      rw [CC, eq_div_of_mul_eq n1 a]
      have : rf (q : K) q * rf ((q : K) - 1) k * (1 + q + (q + k - 1) * 2) / rf (1 + (q : K)) (q + k)
        = rf (q : K) q * 2 * ((q - 1) * q) *
          ((rf ((k : K) + (q - 1)) (q + 2))⁻¹ * (k + (1 + q + (q - 1) * 2) / 2)) := by
        rw [div_eq_iff n1]
        field_simp
        linear_combination (1 + q + (q + k - 1) * 2) * c
      rw [this]; ring
    · ring
  have hB : LT (fun k : ℕ => k * X q (1 + ((q + k : ℕ) : K)) 2 - (q + k) * wittRow K q k) (1 - q)
      (-rf (q : K) q) := by
    have h1 := (LT.lin (0 : K)).mul (LT_u (q := q) (1 : K) 2)
    have h2 := (LT.ratio ((q : K) - 1) 0 q).smul (-(q * rf (q : K) q))
    rw [← sub_eq_add_neg] at h1
    have h3 := h1.add h2
    convert h3 using 1
    · funext k; simp only [wittRow, add_sub_assoc]; ring
    · ring
  have z := hC.zero'
  have s1 := ((hC.mono (d' := 1 - q) (by omega)).smul δ).add (hB.smul η)
  have s1' := s1.congr (g := fun _ => 0) (eventually_atTop.mpr ⟨1, h⟩)
  have e1 := s1'.unique (hB.zero')
  have hη : η = 0 := by simpa [D0] using e1
  subst hη
  have s2 := (hC.smul δ).congr (g := fun _ => 0) (eventually_atTop.mpr ⟨1, fun k hk => by
    simpa using h k hk⟩)
  have e2 := s2.unique z
  exact ⟨by simpa [D0, q1] using e2, rfl⟩

/-- A density tail starting at `a = 1` does not extend to the left. -/
lemma no_zero (hq : 2 ≤ q) {x : ℕ → K} {l : K} (hl : l ≠ 0) (hx : Rel q (wittRow K q) x)
    (h : ∀ n : ℕ, 2 ≤ n → x n = X q (n : K) l) : False := by
  have D0 := D_ne (K := K) hq
  have q1 := qsub_ne (K := K) hq
  have p1 : ∀ n : ℕ, (1 : K) + n ≠ 0 := fun i => by
    exact_mod_cast (by omega : 1 + i ≠ 0)
  set u : ℕ → K := fun i => X q (1 + i) l with hu
  set η := x 1 - X q 1 l with hη
  have h1 : ∀ n : ℕ, 1 ≤ n → x (n + 1) = u n := fun n hn => by
    rw [h _ (by omega), hu]; push_cast; rw [add_comm]
  have hd : ∀ k, (∀ n : ℕ, 1 ≤ n → dl k x (n + 1) = dl k u n) ∧ dl k x 1 = dl k u 0 + η := by
    intro k
    induction k with
    | zero => exact ⟨h1, by simp [hu, hη]⟩
    | succ k ih =>
      refine ⟨fun n hn => ?_, ?_⟩
      · rw [dl_succ, dl_succ, ih.1 n hn, ih.1 (n + 1) (by omega)]
      · rw [dl_succ, dl_succ, ih.2, ih.1 1 le_rfl]; ring
  -- the differences of the tail have order exactly `-1`
  have f0 : (rf (1 : K) (q - 2)) ≠ 0 := rf_ne_of p1 _
  have hw : LT (fun k => dl k u 0) (-1) (rf (q : K) q * l / rf (1 : K) (q - 2)) := by
    have a := ((LT.rfi ((q : K) - 1) 2).mul (LT.lin ((1 + (q - 1) * l) / l))).smul
      (rf (q : K) q * l / rf (1 : K) (q - 2))
    convert a using 1
    · funext k
      have b := dl_X (K := K) (q := q) (l := l) p1 k 0
      have c := rf_add (1 : K) (q - 2) k
      have d := rf_add (1 : K) (q - 2 + k) 2
      have e : (1 : K) + ((q - 2 : ℕ) : K) = q - 1 := by rw [Nat.cast_sub hq]; push_cast; ring
      rw [e] at c
      rw [show q - 2 + k + 2 = q + k by omega, Nat.cast_add, ← add_assoc, e, c] at d
      have n1 := rf_ne_of p1 (q + k)
      have n2 : rf ((k : K) + (q - 1)) 2 ≠ 0 := by
        rw [show (k : K) + (q - 1) = q - 1 + k by ring]
        exact right_ne_zero_of_mul (d ▸ n1)
      have n3 := left_ne_zero_of_mul (left_ne_zero_of_mul (d ▸ n1))
      rw [Nat.cast_zero, add_zero] at b
      rw [eq_div_of_mul_eq n1 b, d, show (k : K) + (q - 1) = q - 1 + k by ring] at *
      have n4 := right_ne_zero_of_mul (left_ne_zero_of_mul n1)
      field_simp
      ring
    · norm_num
    · rw [mul_one, mul_one]
  have c0 : rf (q : K) q * l / rf (1 : K) (q - 2) ≠ 0 := div_ne_zero (mul_ne_zero D0 hl) f0
  have rt1 : Rt (fun k => dl k x 1) := by
    have : Rt (fun k => dl k u 0 + η) := Rt.add ⟨_, _, hw⟩ ⟨_, _, LT.const η⟩
    simpa only [(hd _).2] using this
  have rtn : ∀ n, Rt (fun k => dl k x (n + 1)) := by
    intro n
    induction n with
    | zero => exact rt1
    | succ n ih =>
      have := ih.add (Rt.smul (-1) (ih.shift 1))
      have e : (fun k => dl k x (n + 1 + 1)) =
          fun k => dl k x (n + 1) + (-1) * dl (k + 1) x (n + 1) := by
        funext k; rw [dl_succ]; ring
      rw [e]; exact this
  have hsum : ∀ m k, dl (m + k) x 0 = dl k x 0 - ∑ i ∈ range m, dl (k + i) x 1 := by
    intro m k
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, show m + 1 + k = m + k + 1 by ring, dl_succ, ih, zero_add,
        add_comm m k]; ring
  have rb : Rt (wittRow K q) := by
    have := (LT.ratio ((q : K) - 1) 0 q).smul (rf (q : K) q)
    refine ⟨_, _, this.congr (.of_forall fun k => ?_)⟩
    simp only [wittRow, add_sub_assoc]; ring
  have rS : Rt (fun k => dl k x 0) := by
    have rr := (Rt.mul rb (Rt.sum q fun i => rt1.shift i)).add
      (Rt.smul (-x 0) (rtn (q - 1)))
    have hg := (LT_u (q := q) (0 : K) l).smul (-1)
    have ev : ∀ᶠ k in atTop, dl k x 0 * (-1 * (X q (0 + ((q + k : ℕ) : K)) l - wittRow K q k)) =
        wittRow K q k * ∑ i ∈ range q, dl (k + i) x 1 + -x 0 * dl k x (q - 1 + 1) := by
      refine eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
      have r := hx 0 k hk
      simp only [Nat.cast_id, zero_add] at r
      rw [hsum, h (q + k) (by omega)] at r
      rw [show q - 1 + 1 = q by omega, zero_add]
      linear_combination r
    rcases lead_of_div (h := fun k => dl k x 0) rr hg (by simp [D0, q1, hl]) ev with
      h0 | ⟨d, c, -, h⟩
    · exact ⟨0, 0, (LT.const 0).congr (h0.mono fun _ h => h.symm)⟩
    · exact ⟨d, c, h⟩
  have rT : Rt (fun k : ℕ => dl k x 0 + η * k) := rS.add (Rt.smul η
    ⟨1, 1, by simpa using LT.lin (0 : K)⟩)
  have diff : ∀ k : ℕ, (dl k x 0 + η * k) - (dl (k + 1) x 0 + η * (k + 1 : ℕ)) = dl k u 0 := by
    intro k; rw [dl_succ, zero_add, (hd k).2]; push_cast; ring
  rcases lead rT with h0 | ⟨d, c, hc, hT⟩
  · have := hw.congr (g := fun _ => 0) (by
      filter_upwards [h0, (tendsto_add_atTop_nat 1).eventually h0] with k a b
      rw [← diff, a, b, sub_zero])
    exact c0 (this.unique hw.zero')
  · have s := (hT.step 1).congr (.of_forall diff)
    rcases lt_trichotomy (d - 1) (-1) with h1 | h1 | h1
    · exact c0 (hw.unique (s.mono h1))
    · have d0 : d = 0 := by omega
      rw [h1] at s
      apply c0; rw [hw.unique s, d0]; simp
    · have := s.unique (hw.mono h1)
      have : d = 0 := by simpa [hc] using this
      omega

/-- The conclusion about a ray: all entries but possibly the first are density entries. -/
structure Good (q : ℕ) (x : ℕ → K) (t l : K) : Prop where
  ne : ∀ n : ℕ, t + n ≠ 0
  eq : ∀ n : ℕ, 1 ≤ n → x n = X q (t + n) l
  zero : x 0 = X q t l ∨ (t = 1 ∧ l = 1) ∨ (t = 2 ∧ l = 2)

lemma Good.step (hq : 2 ≤ q) {x : ℕ → K} {t l : K} (hl : l ≠ 0) (hx : Rel q (wittRow K q) x)
    (h : Good q (fun n => x (n + 1)) (t + 1) l) : Good q x t l := by
  have tail : ∀ n : ℕ, 2 ≤ n → x n = X q (t + n) l := fun n hn => by
    have := h.eq (n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega)] at this
    rw [this]; congr 1; push_cast; ring
  have t0 : t ≠ 0 := by
    rintro rfl
    exact no_zero hq hl hx fun n hn => by rw [tail n hn, zero_add]
  have ne : ∀ n : ℕ, t + n ≠ 0 := fun n => by
    rcases n with _ | n
    · simpa using t0
    · have := h.ne n; push_cast; rwa [add_comm (n : K) 1, ← add_assoc]
  have p := pert_eq hq hx ne tail
  have h1 : x 1 = X q (t + 1) l := by
    rcases h.zero with h | h | h
    · exact h
    · exact absurd (by linear_combination h.1) t0
    · have ht : t = 1 := by linear_combination h.1
      obtain ⟨-, rfl⟩ := h
      subst ht
      exact sub_eq_zero.mp (no_two hq p).2
  refine ⟨ne, fun n hn => ?_, ?_⟩
  · rcases hn.eq_or_lt with rfl | hn
    · simpa using h1
    · exact tail n hn
  · by_contra hne
    rw [not_or] at hne
    refine hne.2 (special hq ne hl fun k hk => ?_)
    have := p k hk
    rw [h1, sub_self, zero_mul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne.1)

lemma Good.descend (hq : 2 ≤ q) {x : ℕ → K} {t l : K} (hl : l ≠ 0)
    (hx : Rel q (wittRow K q) x) (N : ℕ) (h : Good q (fun n => x (n + N)) (t + N) l) :
    Good q x t l := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    refine ih (Good.step hq hl (hx.shift N) ?_)
    have e : (fun n => x (n + 1 + N)) = fun n => x (n + (N + 1)) := by
      funext n; congr 1; ring
    rw [e]; push_cast at h; rwa [add_assoc]

/-- The coincidence `X_n(a,0) = X_n(a+1,1)`. -/
lemma X_zero {z : K} (hz : z ≠ 0) (hq : 1 ≤ q) (hz' : z + q ≠ 0) : X q z 0 = X q (z + 1) 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  rw [X, X, rf_succ' z, rf_succ (z + 1)]
  push_cast at hz' ⊢
  rw [show z + 1 + (p + 1 - 1) * 1 = z + (p + 1) by ring, show z + 1 + (p : K) = z + (p + 1) by ring,
    mul_zero, add_zero, mul_comm (rf (z + 1) p), mul_comm _ z, mul_comm _ (z + (p + 1)),
    mul_div_mul_left _ _ hz, mul_div_mul_left _ _ hz']

/-- **Step 2 on a ray.** -/
theorem extend_ray (hq : 2 ≤ q) {x : ℕ → K} (hx : Rel q (wittRow K q) x) {a l : K} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → a + n ≠ 0 ∧ x n = X q (a + n) l) : ∃ t m, m ≠ 0 ∧ Good q x t m := by
  have key : ∀ t m : K, m ≠ 0 → (∀ n : ℕ, N ≤ n → t + n ≠ 0 ∧ x n = X q (t + n) m) →
      Good q x t m := fun t m hm h => by
    refine Good.descend hq hm hx N ⟨fun n => ?_, fun n _ => ?_, Or.inl ?_⟩
    · have := (h (n + N) (by omega)).1
      push_cast at this; rwa [add_assoc, add_comm (N : K)]
    · rw [(h (n + N) (by omega)).2]; congr 1; push_cast; ring
    · simpa using (h N le_rfl).2
  by_cases hl : l = 0
  · subst hl
    refine ⟨a + 1, 1, one_ne_zero, key _ _ one_ne_zero fun n hn => ?_⟩
    have e1 := (h n hn).1
    have e2 := (h (n + 1) (by omega)).1
    have e3 := (h (n + q) (by omega)).1
    push_cast at e2 e3
    rw [show a + 1 + n = a + n + 1 by ring]
    exact ⟨by rwa [add_assoc], by rw [(h n hn).2, X_zero e1 (by omega) (by rwa [add_assoc])]⟩
  · exact ⟨a, l, hl, key a l hl h⟩

/-- **Step 2 on the integers.** -/
theorem extend_int (hq : 2 ≤ q) {x : ℤ → K} (hx : Rel q (wittRow K q) x) {m : ℤ} {t l : K}
    (hl : l ≠ 0) (h : Good q (fun n : ℕ => x (m + n)) (t + m) l) :
    ∀ n : ℤ, t + n ≠ 0 ∧ x n = X q (t + n) l := by
  intro n
  -- start the ray left of both `m` and `n`
  obtain ⟨N, i, m', rfl, hi, rfl⟩ : ∃ (N i : ℕ) (m' : ℤ), m = m' + N ∧ 1 ≤ i ∧ n = m' + i :=
    ⟨(m - min (m - 1) (n - 1)).toNat, (n - min (m - 1) (n - 1)).toNat, min (m - 1) (n - 1),
      by omega, by omega, by omega⟩
  have g := Good.descend (x := fun n : ℕ => x (m' + n)) (t := t + m') hq hl (hx.ray m') N (by
    have e : (fun n : ℕ => x (m' + ((n + N : ℕ) : ℤ))) = fun n : ℕ => x (m' + N + n) := by
      funext n; congr 1; push_cast; ring
    rw [e]; push_cast at h; rwa [add_assoc])
  have a := g.ne i
  have b := g.eq i hi
  push_cast
  rw [← add_assoc]
  exact ⟨a, b⟩

end Action
