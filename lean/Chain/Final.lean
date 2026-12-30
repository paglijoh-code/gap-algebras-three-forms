import Chain.Place
import Chain.Witt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # S5: a sequence with a transcendental difference is not flat at every pole -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset IsLocalRing

/-! ## Periodic residues -/

section Pure
variable {κ : Type*} [Field κ] [CharZero κ]

/-- The leading residues of `Δx` are constant. -/
lemma const_of_square {q : ℕ} (hq : 1 ≤ q) {V : ℕ → κ} (hp : ∀ n, V (n + q) = V n) (h0 : ∃ n, V n ≠ 0)
    (h : ∀ j n, dl j (fun n => V n * ∑ i ∈ range (q + 1), V (n + i)) n =
      dl j V n * ∑ i ∈ range (q + 1 + j), V (n + i)) : ∃ C ≠ 0, ∀ n, V n = C := by
  -- remove one period
  obtain ⟨σ, hσ⟩ : ∃ σ, ∀ n, ∑ i ∈ range q, V (n + i) = σ := by
    refine ⟨∑ i ∈ range q, V i, fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih]
      have a := sum_range_succ (fun i => V (n + i)) q
      rw [sum_range_succ', hp] at a
      simp only [add_zero] at a
      rw [← add_right_cancel a]
      exact sum_congr rfl fun i _ => by congr 1; ring
  have S : ∀ m n, ∑ i ∈ range (q + m), V (n + i) = σ + ∑ i ∈ range m, V (n + i) := by
    intro m n
    rw [sum_range_add, hσ]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show n + (q + i) = n + i + q by ring, hp]
  have sq : ∀ j n, dl j (fun n => V n * V n) n = dl j V n * ∑ i ∈ range (j + 1), V (n + i) := by
    intro j n
    have := h j n
    rw [show q + 1 + j = q + (j + 1) by ring, S] at this
    simp only [S, sum_range_one, add_zero] at this
    rw [show (fun n => V n * (σ + V n)) = fun n => σ * V n + V n * V n from funext fun n => by ring,
      dl_fadd, dl_smul] at this
    linear_combination this
  have three : ∀ n, V n * V (n + 1) + V (n + 1) * V (n + 2) = 2 * (V n * V (n + 2)) := by
    intro n
    have := sq 2 n
    simp only [dl_succ, dl_zero, sum_range_succ, sum_range_zero, zero_add, add_zero, add_assoc,
      Nat.reduceAdd] at this
    linear_combination this
  have hpm : ∀ j n, V (n + j * q) = V n := by
    intro j n
    induction j with
    | zero => simp
    | succ j ih => rw [show n + (j + 1) * q = n + j * q + q by ring, hp, ih]
  have nz : ∀ n, V n ≠ 0 := by
    classical
    by_contra hz
    push Not at hz
    obtain ⟨z, hz⟩ := hz
    obtain ⟨m, hm⟩ := h0
    -- a nonzero entry followed by a zero
    obtain ⟨n, hn, hn1⟩ : ∃ n, V n ≠ 0 ∧ V (n + 1) = 0 := by
      by_contra hno
      push Not at hno
      have : ∀ i, V (m + i) ≠ 0 := fun i => by
        induction i with
        | zero => exact hm
        | succ i ih => exact hno _ ih
      apply this (z + m * q - m)
      rw [show m + (z + m * q - m) = z + m * q by nlinarith [Nat.sub_add_cancel (show m ≤ z + m * q by nlinarith)], hpm, hz]
    have ex : ∃ d, 1 ≤ d ∧ V (n + d) ≠ 0 := ⟨q, hq, by rwa [hp]⟩
    obtain ⟨d1, d2⟩ := Nat.find_spec ex
    have d3 : ∀ i, 1 ≤ i → i < Nat.find ex → V (n + i) = 0 := fun i h1 h2 => by
      by_contra h; exact Nat.find_min ex h2 ⟨h1, h⟩
    generalize Nat.find ex = d at d1 d2 d3
    have n2 : V (n + 2) = 0 := by
      have := three n
      rw [hn1, mul_zero, zero_mul, add_zero] at this
      simpa [hn] using this.symm
    have hd : 3 ≤ d := by
      by_contra hlt
      have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl
      · exact d2 hn1
      · exact d2 n2
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have e0 : V (n + e) = 0 := d3 e (by omega) (by omega)
    have e2 : V (n + (e + 2)) = 0 := by
      have := three (n + e)
      rw [e0, zero_mul, zero_mul, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left d2
    -- sums supported at `0` and `e+1`
    have two : ∀ f : ℕ → κ, (∀ i, 1 ≤ i → i < e + 1 → f i = 0) → f (e + 2) = 0 →
        ∑ i ∈ range (e + 3), f i = f 0 + f (e + 1) := by
      intro f h1 h2
      rw [sum_range_succ, h2, add_zero, sum_range_succ, sum_range_succ',
        sum_eq_zero fun i hi => h1 _ (by omega) (by have := mem_range.mp hi; omega), zero_add]
    have key := sq (e + 2) n
    rw [dl_eq_sum, dl_eq_sum] at key
    simp only [Nat.cast_id] at key
    rw [two _ (fun i h1 h2 => by rw [d3 i h1 h2]; ring) (by rw [e2]; ring),
      two _ (fun i h1 h2 => by rw [d3 i h1 h2]; ring) (by rw [e2]; ring),
      two _ (fun i h1 h2 => d3 i h1 h2) e2] at key
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, add_zero, one_mul] at key
    rw [show (e + 2).choose (e + 1) = e + 2 from Nat.choose_succ_self_right (e + 1)] at key
    have f : V n * V (n + (e + 1)) * (1 + (-1) ^ (e + 1) * ((e + 2 : ℕ) : κ)) = 0 := by
      linear_combination -key
    have g := (mul_eq_zero.mp f).resolve_left (mul_ne_zero hn d2)
    rcases neg_one_pow_eq_or κ (e + 1) with s | s <;> rw [s] at g
    · have : ((e + 3 : ℕ) : κ) = 0 := by push_cast at g ⊢; linear_combination g
      exact absurd this (Nat.cast_ne_zero.mpr (by omega))
    · have : ((e + 1 : ℕ) : κ) = 0 := by push_cast at g ⊢; linear_combination -g
      exact absurd this (Nat.cast_ne_zero.mpr (by omega))
  have aff : ∀ j : ℕ, ∀ n, (V (n + j))⁻¹ = (V n)⁻¹ + j * ((V (n + 1))⁻¹ - (V n)⁻¹) ∧
      (V (n + j + 1))⁻¹ = (V n)⁻¹ + (j + 1) * ((V (n + 1))⁻¹ - (V n)⁻¹) := by
    intro j n
    induction j with
    | zero => exact ⟨by simp, by simp⟩
    | succ j ih =>
      refine ⟨by rw [← add_assoc, ih.2]; push_cast; ring, ?_⟩
      have t : (V (n + j + 2))⁻¹ = 2 * (V (n + j + 1))⁻¹ - (V (n + j))⁻¹ := by
        have a := nz (n + j); have b := nz (n + j + 1); have c := nz (n + j + 2)
        have := three (n + j)
        field_simp; linear_combination this
      rw [show n + (j + 1) + 1 = n + j + 2 by ring, t, ih.1, ih.2]; push_cast; ring
  refine ⟨V 0, nz 0, fun n => ?_⟩
  have step : ∀ n, V (n + 1) = V n := fun n => by
    have := (aff q n).1
    rw [hp, left_eq_add] at this
    have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (by omega : q ≠ 0))
    exact inv_injective (sub_eq_zero.mp this)
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih]

end Pure

/-! ## Flat rays -/

section Local
variable {F : Type*} [Field F] {A : ValuationSubring F}

/-- `Flat` for a ray. -/
def FlatN (A : ValuationSubring F) (y : ℕ → F) : Prop :=
  y 0 ∉ A ∧ ∀ n, A.valuation (y n / y 0 - 1) < 1

lemma ne_zero_of_not_mem {t : F} (h : t ∉ A) : t ≠ 0 := by rintro rfl; exact h (zero_mem A)

namespace FlatN
variable {y : ℕ → F} (h : FlatN A y)
include h

lemma ne : y 0 ≠ 0 := ne_zero_of_not_mem h.1

lemma diff (m n : ℕ) : A.valuation (y m - y n) < A.valuation (y 0) := by
  rw [← v_div_lt h.ne, show (y m - y n) / y 0 = (y m / y 0 - 1) - (y n / y 0 - 1) by ring]
  exact (A.valuation.map_sub _ _).trans_lt (max_lt (h.2 m) (h.2 n))

lemma val (n : ℕ) : A.valuation (y n) = A.valuation (y 0) := by
  have := A.valuation.map_add_eq_of_lt_left (h.diff n 0)
  rwa [add_sub_cancel] at this

lemma mem (n : ℕ) : y n / y 0 ∈ A := mem_iff.mpr (v_div_le h.ne (h.val n).le)

lemma res (n : ℕ) : red A (y n / y 0) = 1 := by
  have := (red_eq_zero (sub_mem (h.mem n) (one_mem A))).mpr (h.2 n)
  rwa [red_sub (h.mem n) (one_mem A), red_one, sub_eq_zero] at this

end FlatN

lemma flatN_of_res {y : ℕ → F} {s : F} (hs : s ∉ A) (hle : ∀ n, A.valuation (y n) ≤ A.valuation s)
    {C : ResidueField A} (hC : C ≠ 0) (h : ∀ n, red A (y n / s) = C) : FlatN A y := by
  have s0 := ne_zero_of_not_mem hs
  have m : ∀ n, y n / s ∈ A := fun n => mem_iff.mpr (v_div_le s0 (hle n))
  have v : A.valuation (y 0) = A.valuation s := by
    refine le_antisymm (hle 0) (not_lt.mp fun hlt => hC ?_)
    rw [← h 0]; exact (red_eq_zero (m 0)).mpr ((v_div_lt s0).mpr hlt)
  have y0A : y 0 ∉ A := by rw [not_mem_iff, v]; exact not_mem_iff.mp hs
  have y0 := ne_zero_of_not_mem y0A
  refine ⟨y0A, fun n => ?_⟩
  rw [show y n / y 0 - 1 = (y n - y 0) / y 0 by field_simp, v_div_lt y0, v, ← v_div_lt s0, sub_div,
    ← red_eq_zero (sub_mem (m _) (m _)), red_sub (m _) (m _), h, h, sub_self]

/-- Nearly `q`-periodic rays have `q`-periodic residues. -/
lemma periodic_res {q : ℕ} (hq : 1 ≤ q) {y : ℕ → F}
    (H : ∀ n s, s ≠ 0 → (∀ i ≤ q, A.valuation (y (n + i)) ≤ A.valuation s) →
      A.valuation (y (n + q) - y n) < A.valuation s) {p : ℕ} (hp : y p ∉ A) :
    ∃ m, y m ∉ A ∧ (∀ n, A.valuation (y n) ≤ A.valuation (y m)) ∧
      ∀ n, red A (y (n + q) / y m) = red A (y n / y m) := by
  obtain ⟨m, _, hm⟩ := exists_max_image (range q) (fun i => A.valuation (y i)) ⟨0, by simp; omega⟩
  have all : ∀ n, A.valuation (y n) ≤ A.valuation (y m) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < q
      · exact hm n (mem_range.mpr hn)
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨n, rfl⟩ : ∃ r, n = r + q := ⟨n - q, by omega⟩
      have h1 := H n (y (n + q)) (by intro h0; rw [h0] at hlt; simp at hlt) fun i hi => by
        rcases eq_or_lt_of_le hi with rfl | hi
        · exact le_rfl
        · exact (ih (n + i) (by omega)).trans hlt.le
      have h2 := (ih n (by omega)).trans_lt hlt
      have h3 := (A.valuation.map_add (y (n + q) - y n) (y n)).trans_lt (max_lt h1 h2)
      rw [sub_add_cancel] at h3
      exact lt_irrefl _ h3
  have mA : y m ∉ A := not_mem_iff.mpr ((not_mem_iff.mp hp).trans_le (all p))
  have m0 := ne_zero_of_not_mem mA
  have mem : ∀ n, y n / y m ∈ A := fun n => mem_iff.mpr (v_div_le m0 (all n))
  refine ⟨m, mA, all, fun n => sub_eq_zero.mp ?_⟩
  rw [← red_sub (mem _) (mem _), red_eq_zero (sub_mem (mem _) (mem _)), ← sub_div, v_div_lt m0]
  exact H n _ m0 fun i _ => all _

variable {q : ℕ} {b : ℕ → F} (hbA : ∀ k, b k ∈ A) {x : ℕ → F} (hx : Rel q b x) (hf : FlatN A x)
include hbA hx hf

lemma rel_y {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : x n * (dl a x (n + q) - dl a x n) =
    dl a x n * (x (n + (q + a)) - x n) - b a * dl q (dl a x) n := by
  have := hx n a ha
  rw [dl_add] at this
  simp only [Nat.cast_id] at this
  linear_combination this

lemma near {a : ℕ} (ha : 1 ≤ a) (n : ℕ) (s : F) (hs : s ≠ 0)
    (h : ∀ i ≤ q, A.valuation (dl a x (n + i)) ≤ A.valuation s) :
    A.valuation (dl a x (n + q) - dl a x n) < A.valuation s := by
  have s0 : 0 < A.valuation s := zero_lt_iff.mpr ((map_ne_zero _).mpr hs)
  have x1 := not_mem_iff.mp hf.1
  have x0 : 0 < A.valuation (x 0) := zero_lt_one.trans x1
  have e := congrArg A.valuation (rel_y hbA hx hf ha n)
  rw [map_mul, hf.val] at e
  refine lt_of_mul_lt_mul_left (a := A.valuation (x 0)) ?_ zero_le
  rw [e]
  refine (A.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul, mul_comm]
    exact (mul_le_mul_right (by simpa using h 0 (by omega)) _).trans_lt
      (mul_lt_mul_of_pos_right (hf.diff _ _) s0)
  · rw [map_mul]
    exact (mul_le_mul' (mem_iff.mp (hbA a)) (v_dl_le (g := A.valuation s) fun i hi => h i hi)).trans_lt
      (mul_lt_mul_of_pos_right x1 s0)

/-- The second-order relation between residues. -/
lemma second {a : ℕ} (ha : 1 ≤ a) {s s1 : F} (hs : s ≠ 0) (hs1 : s1 ∉ A)
    (hy : ∀ n, A.valuation (dl a x n) ≤ A.valuation s)
    (hd : ∀ m n, A.valuation (x (n + m) - x n) ≤ A.valuation s1) (j n : ℕ) :
    dl j (fun n => red A (dl a x n / s) * red A ((x (n + (q + a)) - x n) / s1)) n =
      dl j (fun n => red A (dl a x n / s)) n * red A ((x (n + (q + (j + a))) - x n) / s1) := by
  have s10 := ne_zero_of_not_mem hs1
  let Z : ℕ → F := fun n => x 0 * (dl a x (n + q) - dl a x n) / (s * s1)
  have xn : ∀ n, x n ≠ 0 := fun n => (map_ne_zero A.valuation).mp (by
    rw [hf.val]; exact (map_ne_zero _).mpr hf.ne)
  have um : ∀ n, x 0 / x n ∈ A := fun n => mem_iff.mpr (v_div_le (xn n) (hf.val n).ge)
  have ur : ∀ n, red A (x 0 / x n) = 1 := fun n => by
    have h := red_mul (um n) (hf.mem n)
    rw [show x 0 / x n * (x n / x 0) = 1 by have := xn n; have := hf.ne; field_simp, red_one, hf.res,
      mul_one] at h
    exact h.symm
  have ym : ∀ j n, dl (j + a) x n / s ∈ A := fun j n => mem_iff.mpr (v_div_le hs (by
    rw [dl_add]; exact v_dl_le fun i _ => hy _))
  have dm : ∀ m n, (x (n + m) - x n) / s1 ∈ A := fun m n => mem_iff.mpr (v_div_le s10 (hd m n))
  have res : ∀ j n, x 0 * (dl (j + a) x (n + q) - dl (j + a) x n) / (s * s1) ∈ A ∧
      red A (x 0 * (dl (j + a) x (n + q) - dl (j + a) x n) / (s * s1)) =
      red A (dl (j + a) x n / s) * red A ((x (n + (q + (j + a))) - x n) / s1) := by
    intro j n
    have r := rel_y hbA hx hf (a := j + a) (by omega) n
    have qm : dl q (dl (j + a) x) n / s ∈ A := mem_iff.mpr (v_div_le hs (by
      rw [← dl_add, ← add_assoc, dl_add]; exact v_dl_le fun i _ => hy _))
    have sm : A.valuation (b (j + a) * (dl q (dl (j + a) x) n / s) / s1) < 1 := by
      rw [v_div_lt s10]
      exact (mem_iff.mp (mul_mem (hbA _) qm)).trans_lt (not_mem_iff.mp hs1)
    have smA : b (j + a) * (dl q (dl (j + a) x) n / s) / s1 ∈ A := mem_iff.mpr sm.le
    have pm := mul_mem (ym j n) (dm (q + (j + a)) n)
    have e : x 0 * (dl (j + a) x (n + q) - dl (j + a) x n) / (s * s1) =
        x 0 / x n * (dl (j + a) x n / s * ((x (n + (q + (j + a))) - x n) / s1) -
          b (j + a) * (dl q (dl (j + a) x) n / s) / s1) := by
      have := xn n
      field_simp; linear_combination x 0 * r
    refine ⟨by rw [e]; exact mul_mem (um n) (sub_mem pm smA), ?_⟩
    rw [e, red_mul (um n) (sub_mem pm smA), ur, one_mul, red_sub pm smA, (red_eq_zero smA).mpr sm,
      sub_zero, red_mul (ym j n) (dm _ n)]
  have Zm : ∀ n, Z n ∈ A := fun n => by simpa using (res 0 n).1
  have Zr : (fun n => red A (dl a x n / s) * red A ((x (n + (q + a)) - x n) / s1)) =
      fun n => red A (Z n) := funext fun n => by simpa using (res 0 n).2.symm
  have Ym : ∀ n, dl a x n / s ∈ A := fun n => by simpa using ym 0 n
  have Zd : dl j Z n = x 0 * (dl (j + a) x (n + q) - dl (j + a) x n) / (s * s1) := by
    have : Z = fun n => x 0 / (s * s1) * (dl a x (n + q) - dl a x n) := funext fun n => by
      simp only [Z]; ring
    rw [this, dl_smul, dl_sub, dl_shift, dl_add]; ring
  rw [Zr, ← red_dl' Zm, Zd, (res j n).2, ← red_dl' Ym, dl_div, dl_add]

variable [CharZero (ResidueField A)] (hq : 1 ≤ q)
include hq

/-- Differences of `x` in terms of `Δx`. -/
lemma tele (m n : ℕ) : x (n + m) - x n = -∑ i ∈ range m, dl 1 x (n + i) := by
  have : ∀ i, dl 1 x (n + i) = x (n + i) - x (n + (i + 1)) := fun i => by rw [dl_one, add_assoc]
  simp only [this, sum_range_sub', add_zero, neg_sub]

lemma red_sum {ι : Type*} (S : Finset ι) {f : ι → F} (h : ∀ i, f i ∈ A) :
    red A (∑ i ∈ S, f i) = ∑ i ∈ S, red A (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using red_zero
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, red_add (h a) (sum_mem fun i _ => h i), ih]

lemma tele_res {s1 : F} (hs1 : s1 ≠ 0) (h : ∀ n, A.valuation (dl 1 x n) ≤ A.valuation s1) (m n : ℕ) :
    red A ((x (n + m) - x n) / s1) = -∑ i ∈ range m, red A (dl 1 x (n + i) / s1) := by
  have mm : ∀ i, dl 1 x (n + i) / s1 ∈ A := fun i => mem_iff.mpr (v_div_le hs1 (h _))
  have := red_sub (zero_mem A) (sum_mem (t := range m) fun i _ => mm i)
  rw [zero_sub, red_zero, zero_sub, red_sum hbA hx hf hq _ mm] at this
  rw [tele hbA hx hf hq, neg_div, sum_div, this]

/-- Step 2: `Δx` is flat if it has a pole. -/
lemma flat_one {p : ℕ} (hp : dl 1 x p ∉ A) : FlatN A (dl 1 x) := by
  obtain ⟨m, mA, hm, per⟩ := periodic_res hq (near hbA hx hf le_rfl) hp
  have m0 := ne_zero_of_not_mem mA
  have hd : ∀ j n, A.valuation (x (n + j) - x n) ≤ A.valuation (dl 1 x m) := fun j n => by
    rw [tele hbA hx hf hq, Valuation.map_neg]; exact A.valuation.map_sum_le fun i _ => hm _
  obtain ⟨C, hC, h⟩ := const_of_square hq (V := fun n => red A (dl 1 x n / dl 1 x m)) per
    ⟨m, by rw [div_self m0, red_one]; exact one_ne_zero⟩ fun j n => by
      have := second hbA hx hf le_rfl m0 mA hm hd j n
      simp only [tele_res hbA hx hf hq m0 hm, mul_neg] at this
      have e := dl_smul j (-1) (fun n => red A (dl 1 x n / dl 1 x m) *
        ∑ i ∈ range (q + 1), red A (dl 1 x (n + i) / dl 1 x m)) n
      simp only [neg_one_mul] at e
      rw [e, neg_inj, show q + (j + 1) = q + 1 + j by ring] at this
      exact this
  exact flatN_of_res mA hm hC h

/-- Differences of `x` over any distance have a pole with residue `-m`. -/
lemma diff_res (h1 : FlatN A (dl 1 x)) (m n : ℕ) :
    red A ((x (n + m) - x n) / dl 1 x 0) = -m := by
  rw [tele_res hbA hx hf hq h1.ne (fun n => (h1.val n).le)]
  simp [h1.res]

lemma diff_not_mem (h1 : FlatN A (dl 1 x)) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : x (n + m) - x n ∉ A := by
  intro hmem
  have := diff_res hbA hx hf hq h1 m n
  rw [(red_eq_zero (mem_iff.mpr (v_div_le h1.ne ((mem_iff.mp hmem).trans
    (not_mem_iff.mp h1.1).le)))).mpr ((v_div_lt h1.ne).mpr ((mem_iff.mp hmem).trans_lt
    (not_mem_iff.mp h1.1)))] at this
  exact absurd (neg_eq_zero.mp this.symm) (Nat.cast_ne_zero.mpr (by omega))

/-- Step 3: every difference with a pole is flat. -/
lemma flat_all (h1 : FlatN A (dl 1 x)) {a : ℕ} (ha : 1 ≤ a) {p : ℕ} (hp : dl a x p ∉ A) :
    FlatN A (dl a x) := by
  obtain ⟨m, mA, hm, _⟩ := periodic_res hq (near hbA hx hf ha) hp
  have m0 := ne_zero_of_not_mem mA
  have hd : ∀ j n, A.valuation (x (n + j) - x n) ≤ A.valuation (dl 1 x 0) := fun j n => by
    rw [tele hbA hx hf hq, Valuation.map_neg]; exact A.valuation.map_sum_le fun i _ => (h1.val _).le
  have step : ∀ n, red A (dl a x (n + 1) / dl a x m) = red A (dl a x n / dl a x m) := fun n => by
    have := second hbA hx hf ha m0 h1.1 hm hd 1 n
    simp only [diff_res hbA hx hf hq h1] at this
    simp only [dl_one] at this
    push_cast at this
    linear_combination -this
  have c : ∀ n, red A (dl a x n / dl a x m) = red A (dl a x 0 / dl a x m) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [step, ih]
  refine flatN_of_res mA hm (C := 1) one_ne_zero fun n => ?_
  rw [c n, ← c m, div_self m0, red_one]

end Local

/-! ## The degree bound -/

section Degree
open Polynomial
variable {K F : Type*} [Field K] [Field F] [Algebra K F] {A : ValuationSubring F}

lemma val_aeval (hA : ∀ c : K, algebraMap K F c ∈ A) {t : F} (ht : t ∉ A) {p : K[X]} (hp : p ≠ 0) :
    A.valuation (aeval t p) = A.valuation t ^ p.natDegree := by
  classical
  have h1 := not_mem_iff.mp ht
  have lc : A.valuation (algebraMap K F (p.coeff p.natDegree) * t ^ p.natDegree) =
      A.valuation t ^ p.natDegree := by
    rw [map_mul, val_const A hA (show p.coeff p.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hp), one_mul, map_pow]
  rw [aeval_eq_sum_range]
  simp only [Algebra.smul_def]
  rw [A.valuation.map_sum_eq_of_lt (j := p.natDegree) (by simp), lc]
  intro i hi
  have hi : i < p.natDegree := by
    simp only [mem_sdiff, mem_range, mem_singleton] at hi; omega
  rw [lc, map_mul, map_pow]
  exact ((mul_le_mul_left (mem_iff.mp (hA _)) _).trans (one_mul _).le).trans_lt (pow_lt_pow_right₀ h1 hi)

/-- Elements with decreasing pole orders are independent over `K(t)`. -/
lemma indep (hA : ∀ c : K, algebraMap K F c ∈ A) {t : F} (ht : t ∉ A) {N : ℕ} {y : Fin N → F}
    (h1 : ∀ i, 1 < A.valuation (y i)) (h2 : ∀ i, A.valuation (y i) ≤ A.valuation t)
    (hinj : ∀ i j, A.valuation (y i) = A.valuation (y j) → i = j) :
    LinearIndependent (IntermediateField.adjoin K {t}) y := by
  classical
  have t1 := not_mem_iff.mp ht
  have t0 : A.valuation t ≠ 0 := (zero_lt_one.trans t1).ne'
  have pw : ∀ e : IntermediateField.adjoin K {t}, e ≠ 0 → ∃ m : ℤ, A.valuation (e : F) = A.valuation t ^ m := by
    intro e he
    obtain ⟨r, s, h⟩ := IntermediateField.mem_adjoin_simple_iff K (e : F) |>.mp e.2
    have he' : (e : F) ≠ 0 := by simpa using he
    have r0 : r ≠ 0 := by rintro rfl; exact he' (by rw [h]; simp)
    have s0 : s ≠ 0 := by rintro rfl; exact he' (by rw [h]; simp)
    exact ⟨r.natDegree - s.natDegree, by
      rw [h, map_div₀, val_aeval hA ht r0, val_aeval hA ht s0, zpow_sub₀ t0, zpow_natCast, zpow_natCast]⟩
  rw [linearIndependent_iff']
  intro S g hg
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0, hg0⟩ := hne
  obtain ⟨j, hj, hmax⟩ := exists_max_image (S.filter fun i => g i ≠ 0)
    (fun i => A.valuation ((g i : F) * y i)) ⟨i0, by simp [hi0, hg0]⟩
  obtain ⟨hjS, hgj⟩ := mem_filter.mp hj
  have yj : y j ≠ 0 := by intro h; have := h1 j; rw [h] at this; simp at this
  have gj : (g j : F) ≠ 0 := by simpa using hgj
  have low : ∀ i j, g i ≠ 0 → g j ≠ 0 → ∀ m m' : ℤ, A.valuation (g i : F) = A.valuation t ^ m →
      A.valuation (g j : F) = A.valuation t ^ m' → m < m' →
      A.valuation ((g i : F) * y i) < A.valuation ((g j : F) * y j) := by
    intro i j _ _ m m' e e' hlt
    rw [map_mul, map_mul, e, e']
    calc A.valuation t ^ m * A.valuation (y i) ≤ A.valuation t ^ m * A.valuation t :=
          mul_le_mul_right (h2 i) _
      _ = A.valuation t ^ (m + 1) := by rw [zpow_add₀ t0, zpow_one]
      _ ≤ A.valuation t ^ m' := zpow_le_zpow_right₀ t1.le (by omega)
      _ < A.valuation t ^ m' * A.valuation (y j) :=
          lt_mul_of_one_lt_right (zpow_pos (zero_lt_one.trans t1) _) (h1 j)
  have sum0 : ∑ i ∈ S, (g i : F) * y i = 0 := by simpa [Algebra.smul_def] using hg
  have := A.valuation.map_sum_eq_of_lt (f := fun i => (g i : F) * y i) hjS fun i hi => by
    obtain ⟨hiS, hij⟩ := mem_sdiff.mp hi
    have hij : i ≠ j := by simpa using hij
    by_cases gi : g i = 0
    · simp only [gi, ZeroMemClass.coe_zero, zero_mul, map_zero]
      exact zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (mul_ne_zero gj yj))
    · refine lt_of_le_of_ne (hmax i (by simp [hiS, gi])) fun e => hij ?_
      obtain ⟨m, hm⟩ := pw _ gi
      obtain ⟨m', hm'⟩ := pw _ hgj
      rcases lt_trichotomy m m' with h | h | h
      · exact absurd e (low i j gi hgj m m' hm hm' h).ne
      · subst h
        rw [map_mul, map_mul, hm, hm'] at e
        exact hinj i j (mul_left_cancel₀ (zpow_ne_zero _ t0) e)
      · exact absurd e (low j i hgj gi m' m hm' hm h).ne'
  rw [sum0, map_zero] at this
  exact (_root_.map_ne_zero A.valuation).mpr (mul_ne_zero gj yj) this.symm

lemma mem_range_of_algebraic [IsAlgClosed K] {t : F} (h : ¬ Transcendental K t) :
    ∃ c, algebraMap K F c = t := by
  have h : IsIntegral K t := (not_not.mp h : IsAlgebraic K t).isIntegral
  exact minpoly.mem_range_of_degree_eq_one K t
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h))

end Degree

/-- S5 on a ray. -/
theorem no_flat_ray {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {q : ℕ} {F : Type*} [Field F]
    [Algebra K F] (hq : 2 ≤ q) (b : ℕ → K)
    (u : ℕ → F) (hr : Rel q (fun k => algebraMap K F (b k)) u)
    (hw' : Transcendental K (dl 1 u 0))
    (hfl : ∀ A : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ A) → (∃ n, u n ∉ A) →
      FlatN A u) : False := by
  have dmem : ∀ (A : ValuationSubring F) (j a : ℕ), (∀ n, dl a u n ∈ A) → ∀ n, dl (j + a) u n ∈ A :=
    fun A j a h n => by rw [dl_add]; exact dl_mem h j n
  have pole0 : ∀ (A : ValuationSubring F) (a n : ℕ), dl a u n ∉ A → ∃ n, u n ∉ A := by
    intro A a n h
    by_contra hno
    push Not at hno
    exact h (dl_mem hno a n)
  have pole1 : ∀ (A : ValuationSubring F) (a a' n : ℕ), a' ≤ a → dl a u n ∉ A → ∃ n, dl a' u n ∉ A := by
    intro A a a' n haa h
    by_contra hno
    push Not at hno
    apply h
    have := dmem A (a - a') a' hno n
    rwa [Nat.sub_add_cancel haa] at this
  obtain ⟨A0, hA0, hp0⟩ := exists_place _ hw'
  have f0 := hfl A0 hA0 (pole0 A0 _ _ hp0)
  have := charZero_residue A0 hA0
  have f1 := flat_one (fun k => hA0 (b k)) hr f0 (by omega) hp0
  -- step 1: a finite extension of `K(u 0)`
  let E := IntermediateField.adjoin K {u 0}
  have alg : ∀ n, IsIntegral E (u n) := by
    intro n
    by_contra hn
    have ht : Transcendental E (u n) := fun h => hn h.isIntegral
    obtain ⟨A, hA, hp⟩ := exists_place _ ht
    have h0 := (hfl A (fun c => by
      have := hA (algebraMap K E c)
      rwa [← IsScalarTower.algebraMap_apply] at this) ⟨n, hp⟩).1
    exact h0 (hA ⟨u 0, IntermediateField.mem_adjoin_simple_self K (u 0)⟩)
  let L := IntermediateField.adjoin E (u '' (Finset.range (q + 1) : Set ℕ))
  have : FiniteDimensional E L := by
    have : Finite (u '' (Finset.range (q + 1) : Set ℕ)) :=
      ((Finset.range (q + 1)).finite_toSet.image u).to_subtype
    refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
    obtain ⟨n, _, rfl⟩ := hy
    exact alg n
  have kL : ∀ c : K, algebraMap K F c ∈ L := fun c => by
    rw [IsScalarTower.algebraMap_apply K E F]; exact L.algebraMap_mem _
  have uL : ∀ n, u n ∈ L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < q + 1
      · exact IntermediateField.subset_adjoin _ _ ⟨n, by simpa using hn, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ m, n = m + (q + 1) := ⟨n - (q + 1), by omega⟩
      have r := hr n 1 le_rfl
      simp only [Nat.cast_id, dl_one] at r
      have ds : dl (q + 1) u n = ∑ i ∈ Finset.range (q + 1), (-1) ^ i * ((q + 1).choose i : F) * u (n + i)
          + (-1) ^ (q + 1) * u (n + (q + 1)) := by
        rw [dl_eq_sum, sum_range_succ]; simp
      rw [ds] at r
      set S := ∑ i ∈ Finset.range (q + 1), (-1) ^ i * ((q + 1).choose i : F) * u (n + i)
      have SL : S ∈ L := sum_mem fun i hi => mul_mem (mul_mem (pow_mem (neg_mem (one_mem L)) _)
        (natCast_mem L _)) (ih _ (by have := mem_range.mp hi; omega))
      set c : F := u (n + 1) - 2 * u n + algebraMap K F (b 1) * (-1) ^ (q + 1)
      have cL : c ∈ L := add_mem (sub_mem (ih _ (by omega)) (mul_mem (ofNat_mem L 2) (ih _ (by omega))))
        (mul_mem (kL _) (pow_mem (neg_mem (one_mem L)) _))
      have c0 : c ≠ 0 := by
        intro h0
        have e : u n = (u (n + 1) - u n) + algebraMap K F (b 1) * (-1) ^ (q + 1) := by
          linear_combination -h0
        have v := congrArg A0.valuation e
        have b1 : algebraMap K F (b 1) * (-1) ^ (q + 1) ∈ A0 :=
          mul_mem (hA0 _) (pow_mem (neg_mem (one_mem A0)) _)
        rw [f0.val] at v
        exact absurd v ((A0.valuation.map_add _ _).trans_lt (max_lt (f0.diff _ _)
          ((mem_iff.mp b1).trans_lt (not_mem_iff.mp f0.1)))).ne'
      have e : u (n + (q + 1)) = -(u n * u (n + q) + algebraMap K F (b 1) * S) / c := by
        rw [← add_assoc] at r ⊢
        rw [eq_div_iff c0]; linear_combination r
      rw [e]
      exact div_mem (neg_mem (add_mem (mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (mul_mem (kL _) SL))) cL
  have dL : ∀ a n, dl a u n ∈ L := fun a n => by
    rw [dl_eq_sum]
    exact sum_mem fun i _ => mul_mem (mul_mem (pow_mem (neg_mem (one_mem L)) _)
      (natCast_mem L _)) (uL _)
  -- step 4: high differences are constants
  have const : ∃ a, ∀ n, ∃ c, algebraMap K F c = dl a u n := by
    refine ⟨Module.finrank E L + 1, fun n => mem_range_of_algebraic fun ht => ?_⟩
    obtain ⟨A, hA, hp⟩ := exists_place _ ht
    have := charZero_residue A hA
    have g0 := hfl A hA (pole0 A _ _ hp)
    obtain ⟨p1, hp1⟩ := pole1 A _ 1 n (by omega) hp
    have g1 := flat_one (fun k => hA (b k)) hr g0 (by omega) hp1
    have g : ∀ a ≤ Module.finrank E L + 1, FlatN A (dl a u) := by
      intro a ha
      rcases Nat.eq_zero_or_pos a with rfl | h0
      · exact g0
      · obtain ⟨p, hp⟩ := pole1 A _ a n ha hp
        exact flat_all (fun k => hA (b k)) hr g0 (by omega) g1 h0 hp
    have dec : ∀ a a', a' ≤ Module.finrank E L + 1 → a < a' →
        A.valuation (dl a' u 0) < A.valuation (dl a u 0) := by
      intro a a' ha' hlt
      induction a', hlt using Nat.le_induction with
      | base => rw [dl_succ]; exact (g a (by omega)).diff _ _
      | succ a' h ih =>
        refine lt_trans ?_ (ih (by omega))
        rw [dl_succ]; exact (g a' (by omega)).diff _ _
    let y : Fin (Module.finrank E L + 1) → L := fun i => ⟨dl i u 0, dL _ _⟩
    have li : LinearIndependent E (fun i => (y i : F)) := by
      refine indep hA g0.1 (fun i => not_mem_iff.mp (g i (by omega)).1) (fun i => ?_) fun i j e => ?_
      · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
        · simp only [y, h0]; exact le_rfl
        · exact (dec 0 i (by omega) h0).le
      · rcases lt_trichotomy (i : ℕ) j with h | h | h
        · exact absurd e (dec i j (by omega) h).ne'
        · exact Fin.ext h
        · exact absurd e (dec j i (by omega) h).ne
    have li' : LinearIndependent E y := LinearIndependent.of_comp L.val.toLinearMap li
    have := li'.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  -- steps 5 and 6
  classical
  have hc := Nat.find_spec const
  have hmin : ∀ a, a < Nat.find const → ¬ _ := fun a ha => Nat.find_min const ha
  generalize Nat.find const = a at hc hmin
  have ha : 2 ≤ a := by
    by_contra hlt
    have : a = 0 ∨ a = 1 := by omega
    apply hw'
    rcases this with rfl | rfl
    · obtain ⟨c, e⟩ := hc 0
      obtain ⟨c', e'⟩ := hc 1
      rw [dl_zero] at e e'
      rw [dl_one, ← e, zero_add, ← e', ← map_sub]; exact isAlgebraic_algebraMap _
    · obtain ⟨c, e⟩ := hc 0
      rw [← e]; exact isAlgebraic_algebraMap _
  have cA : ∀ n, dl a u n ∈ A0 := fun n => by obtain ⟨c, e⟩ := hc n; rw [← e]; exact hA0 c
  have hbA : ∀ k, algebraMap K F (b k) ∈ A0 := fun k => hA0 _
  have zero : ∀ n, dl a u n = 0 := by
    intro n
    have r := rel_y hbA hr f0 (a := a) (by omega) n
    have qm : algebraMap K F (b a) * dl q (dl a u) n ∈ A0 := mul_mem (hbA _) (dl_mem cA _ _)
    have per : dl a u (n + q) = dl a u n := by
      obtain ⟨c, e⟩ := hc n
      obtain ⟨c', e'⟩ := hc (n + q)
      rw [← e, ← e']
      by_contra hne
      have hne : c' - c ≠ 0 := fun h => hne (by rw [sub_eq_zero.mp h])
      have v := congrArg A0.valuation r
      rw [← e, ← e', ← map_sub, map_mul, val_const A0 hA0 hne, mul_one, f0.val] at v
      refine absurd v ((A0.valuation.map_sub _ _).trans_lt (max_lt ?_ ?_)).ne'
      · rw [map_mul]
        exact (mul_le_mul_left (mem_iff.mp (hA0 c)) _).trans_lt (by rw [one_mul]; exact f0.diff _ _)
      · exact (mem_iff.mp qm).trans_lt (not_mem_iff.mp f0.1)
    rw [per, sub_self, mul_zero] at r
    by_contra hne
    refine diff_not_mem hbA hr f0 (by omega) f1 (m := q + a) (by omega) n ?_
    have e : u (n + (q + a)) - u n = (dl a u n)⁻¹ * (algebraMap K F (b a) * dl q (dl a u) n) := by
      field_simp; linear_combination -r
    rw [e]
    refine mul_mem ?_ qm
    obtain ⟨c, e⟩ := hc n
    rw [← e, ← map_inv₀]; exact hA0 _
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have con : ∀ n, dl a u n = dl a u 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih]; have := zero n; rw [dl_succ] at this; exact (sub_eq_zero.mp this).symm
  refine hmin a (by omega) fun n => ⟨0, ?_⟩
  rw [map_zero, con]
  have r := rel_y hbA hr f0 (a := a) (by omega) 0
  have z : dl q (dl a u) 0 = 0 := by
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [dl_succ, dl_congr p (0 + 1) (g := dl a u) fun _ _ => rfl]
    have : ∀ m, dl p (dl a u) m = dl p (fun _ => dl a u 0) 0 := fun m => by
      rw [← show (fun i => dl a u (i + m)) = fun _ => dl a u 0 from funext fun i => con _, dl_shift,
        zero_add]
    rw [this, this, sub_self]
  rw [con (0 + q), sub_self, mul_zero, z, mul_zero, sub_zero] at r
  refine ((mul_eq_zero.mp r.symm).resolve_right fun h => ?_).symm
  exact diff_not_mem hbA hr f0 (by omega) f1 (m := q + a) (by omega) 0 (h ▸ zero_mem A0)

/-- S5. -/
theorem no_flat {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {q : ℕ} {F : Type*} [Field F]
    [Algebra K F] (hq : 2 ≤ q) (b : ℕ → K)
    (x : ℤ → F) (hx : Rel q (fun k => algebraMap K F (b k)) x)
    (hw : Transcendental K (x 0 - x 1))
    (hflat : ∀ A : ValuationSubring F, (∀ c : K, algebraMap K F c ∈ A) → (∃ n, x n ∉ A) →
      Flat A x) : False := by
  have hr := hx.ray 0
  simp only [zero_add] at hr
  refine no_flat_ray hq b _ hr (by rw [dl_one]; simpa using hw) fun A hA ⟨n, hn⟩ => ?_
  obtain ⟨h1, h2⟩ := hflat A hA ⟨n, hn⟩
  exact ⟨by simpa using h1, fun n => by simpa using h2 n⟩

end Chain
