import Chain.Commute

/-! # Reduction at a place, and P2: pole orders on a ray attain a maximum -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset IsLocalRing

section Red
variable {F : Type*} [Field F] (A : ValuationSubring F)

open Classical in
/-- Residue of an integral element, extended by zero. -/
noncomputable def red (t : F) : ResidueField A := if h : t ∈ A then residue A ⟨t, h⟩ else 0

variable {A}

lemma red_of_mem {t : F} (h : t ∈ A) : red A t = residue A ⟨t, h⟩ := dite_eq_left h

lemma red_add {s t : F} (hs : s ∈ A) (ht : t ∈ A) : red A (s + t) = red A s + red A t := by
  rw [red_of_mem hs, red_of_mem ht, red_of_mem (add_mem hs ht), ← map_add]; rfl

lemma red_sub {s t : F} (hs : s ∈ A) (ht : t ∈ A) : red A (s - t) = red A s - red A t := by
  rw [red_of_mem hs, red_of_mem ht, red_of_mem (sub_mem hs ht), ← map_sub]; rfl

lemma red_mul {s t : F} (hs : s ∈ A) (ht : t ∈ A) : red A (s * t) = red A s * red A t := by
  rw [red_of_mem hs, red_of_mem ht, red_of_mem (mul_mem hs ht), ← map_mul]; rfl

lemma red_one : red A 1 = 1 := by rw [red_of_mem (one_mem A)]; exact map_one _

lemma red_zero : red A 0 = 0 := by rw [red_of_mem (zero_mem A)]; exact map_zero _

lemma red_eq_zero {t : F} (h : t ∈ A) : red A t = 0 ↔ A.valuation t < 1 := by
  rw [red_of_mem h, residue_eq_zero_iff]; exact (A.valuation_lt_one_iff ⟨t, h⟩)

lemma red_natCast (n : ℕ) : red A (n : F) = n := by
  rw [red_of_mem (natCast_mem A n)]; exact map_natCast (residue A) n

lemma mem_iff {t : F} : t ∈ A ↔ A.valuation t ≤ 1 := (A.valuation_le_one_iff t).symm

lemma not_mem_iff {t : F} : t ∉ A ↔ 1 < A.valuation t := by rw [mem_iff, not_le]

variable {ι : Type*} [AddCommMonoidWithOne ι]

lemma v_dl_le {x : ι → F} {g : A.ValueGroup} {k : ℕ} {n : ι}
    (h : ∀ i : ℕ, i ≤ k → A.valuation (x (n + (i : ι))) ≤ g) : A.valuation (dl k x n) ≤ g := by
  induction k generalizing n with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    rw [dl_succ]
    refine (A.valuation.map_sub _ _).trans (max_le (ih fun i hi => h i (by omega)) (ih fun i hi => ?_))
    have := h (i + 1) (by omega)
    push_cast at this
    rwa [add_right_comm, add_assoc]

lemma red_dl {x : ι → F} {k : ℕ} {n : ι} (h : ∀ i : ℕ, i ≤ k → x (n + (i : ι)) ∈ A) :
    red A (dl k x n) = dl k (fun i => red A (x i)) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h1 : ∀ i : ℕ, i ≤ k → x (n + 1 + (i : ι)) ∈ A := fun i hi => by
      have := h (i + 1) (by omega)
      push_cast at this
      rwa [add_right_comm, add_assoc]
    have h0 : ∀ i : ℕ, i ≤ k → x (n + (i : ι)) ∈ A := fun i hi => h i (by omega)
    rw [dl_succ, dl_succ, red_sub, ih h0, ih h1]
    · exact mem_iff.mpr (v_dl_le fun i hi => mem_iff.mp (h0 i hi))
    · exact mem_iff.mpr (v_dl_le fun i hi => mem_iff.mp (h1 i hi))

lemma dl_div (x : ι → F) (c : F) (k : ℕ) (n : ι) : dl k (fun i => x i / c) n = dl k x n / c := by
  simp only [div_eq_inv_mul]; exact dl_smul k c⁻¹ x n

lemma v_div_le {s c : F} (_hc : c ≠ 0) (h : A.valuation s ≤ A.valuation c) :
    A.valuation (s / c) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ h zero_le

lemma v_div_lt {s c : F} (hc : c ≠ 0) : A.valuation (s / c) < 1 ↔ A.valuation s < A.valuation c := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero _).mpr hc))]

/-- Dividing (R) by a maximal pole and reducing removes the row. -/
lemma red_rel {q : ℕ} {b : ℕ → F} (hbA : ∀ k, b k ∈ A) {x : ι → F} (hx : Rel q b x) {c : F}
    (hc : 1 < A.valuation c) (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c) :
    Rel q 0 (fun n => red A (x n / c)) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hv0 : (0 : A.ValueGroup) < A.valuation c := zero_lt_one.trans hc
  have m : ∀ n, x n / c ∈ A := fun n => mem_iff.mpr (v_div_le hc0 (hmax n))
  have md : ∀ k n, dl k x n / c ∈ A := fun k n =>
    mem_iff.mpr (v_div_le hc0 (v_dl_le fun i _ => hmax _))
  have rd : ∀ k n, dl k (fun n => red A (x n / c)) n = red A (dl k x n / c) := fun k n => by
    rw [← dl_div, red_dl fun i _ => m _]
  intro n k hk
  rw [rd, rd, rd]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  rw [← red_mul (m _) (md _ _), ← red_mul (md _ _) (m _),
    ← red_sub (mul_mem (m _) (md _ _)) (mul_mem (md _ _) (m _)),
    red_eq_zero (sub_mem (mul_mem (m _) (md _ _)) (mul_mem (md _ _) (m _)))]
  have e : x n / c * (dl k x (n + (q : ι)) / c) - dl k x n / c * (x (n + ((q + k : ℕ) : ι)) / c)
      = -(b k * (dl (q + k) x n / c)) / c := by
    have := hx n k hk
    field_simp
    linear_combination this
  rw [e, v_div_lt hc0, Valuation.map_neg]
  exact (mem_iff.mp (mul_mem (hbA k) (md _ _))).trans_lt hc

variable [CharZero (ResidueField A)] {q : ℕ} {b : ℕ → F}

/-- The gap lemma for pole orders. -/
lemma vgap (hbA : ∀ k, b k ∈ A) {x : ℕ → F} (hx : Rel q b x) {L D h : ℕ} (hLh : L ≤ h)
    (h1 : 1 < A.valuation (x h)) (hlt : ∀ i, h ≤ i + L → i < h → A.valuation (x i) < A.valuation (x h))
    (hle : ∀ i, i ≤ h + D → A.valuation (x i) ≤ A.valuation (x h))
    (hmid : ∀ r, L ≤ r → r ≤ D → A.valuation (x (h + r)) < A.valuation (x h))
    (ha : ∀ i, i ≤ h + q + D → A.valuation (x i) ≤ A.valuation (x (h + q + D))) : False := by
  set c := x h with hc
  set d := x (h + q + D) with hd
  have hcd : A.valuation c ≤ A.valuation d := ha h (by omega)
  have hc0 : c ≠ 0 := by intro h0; simp [h0] at h1
  have hd0 : (0 : A.ValueGroup) < A.valuation d := zero_lt_one.trans (h1.trans_le hcd)
  have m : ∀ i, i ≤ h + D → x i / c ∈ A := fun i hi => mem_iff.mpr (v_div_le hc0 (hle i hi))
  have key := binom_core (L := L) (D := D) (s := 0) (fun r => red A (x (h + r) / c))
    (fun r a b => (red_eq_zero (m _ (by omega))).mpr ((v_div_lt hc0).mpr (hmid r a b))) ?_ 0
    (Nat.zero_le _)
  · simp only [add_zero, ← hc, div_self hc0, red_one] at key
    exact one_ne_zero key
  intro l hl1 hl2
  have r := hx (h - l) (D + l) (by omega)
  simp only [Nat.cast_id] at r
  rw [show h - l + (q + (D + l)) = h + q + D by omega, ← hd] at r
  have v1 : A.valuation (dl (D + l) x (h - l)) < A.valuation c := by
    have e : dl (D + l) x (h - l) * d = x (h - l) * dl (D + l) x (h - l + q) +
        b (D + l) * dl (q + (D + l)) x (h - l) := by linear_combination -r
    have e2 := congrArg A.valuation e
    rw [map_mul] at e2
    refine lt_of_mul_lt_mul_right (a := A.valuation d) ?_ zero_le
    rw [e2]
    refine (A.valuation.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      refine (mul_le_mul_right (v_dl_le (g := A.valuation d) fun i hi => ha _ ?_) _).trans_lt ?_
      · simp only [Nat.cast_id]; omega
      · exact mul_lt_mul_of_pos_right (hlt _ (by omega) (by omega)) hd0
    · rw [map_mul]
      refine (mul_le_mul' (mem_iff.mp (hbA _)) (v_dl_le (g := A.valuation d) fun i hi => ha _ ?_)).trans_lt ?_
      · simp only [Nat.cast_id]; omega
      · exact mul_lt_mul_of_pos_right h1 hd0
  have r0 : dl (D + l) (fun i => red A (x i / c)) (h - l) = 0 := by
    rw [← red_dl (x := fun i => x i / c) fun i hi => m _ (by simp only [Nat.cast_id]; omega),
      dl_div, red_eq_zero (mem_iff.mpr (v_div_le hc0 v1.le)), v_div_lt hc0]
    exact v1
  rw [dl_pad (l := l) D fun i hi => (red_eq_zero (m _ (by simp only [Nat.cast_id]; omega))).mpr
    ((v_div_lt hc0).mpr (hlt _ (by simp only [Nat.cast_id]; omega) (by simp only [Nat.cast_id]; omega)))] at r0
  rw [← (mul_eq_zero.mp r0).resolve_left (pow_ne_zero _ (by simp))]
  refine sum_congr rfl fun r _ => ?_
  congr 4
  simp only [Nat.cast_id]; omega

/-- P2. Pole orders on a ray attain a maximum. -/
lemma max_ray (hq : 2 ≤ q) (hbA : ∀ k, b k ∈ A) {x : ℕ → F} (hx : Rel q b x) {p : ℕ}
    (hp : x p ∉ A) : ∃ h, x h ∉ A ∧ ∀ n, A.valuation (x n) ≤ A.valuation (x h) := by
  classical
  by_contra hno
  push Not at hno
  set v : ℕ → A.ValueGroup := fun n => A.valuation (x n) with hv
  -- maxima of initial segments
  have seg : ∀ N, ∃ m ≤ N, ∀ i ≤ N, v i ≤ v m := by
    intro N
    obtain ⟨m, hm, h⟩ := exists_max_image (range (N + 1)) v ⟨0, by simp⟩
    exact ⟨m, by simpa [Nat.lt_succ_iff] using hm, fun i hi => h i (by simpa [Nat.lt_succ_iff] using hi)⟩
  have record : ∀ N, p ≤ N → ∃ j, N < j ∧ ∀ i, i < j → v i < v j := by
    intro N hN
    obtain ⟨m, hm, h⟩ := seg N
    have hmA : x m ∉ A := not_mem_iff.mpr ((not_mem_iff.mp hp).trans_le (h p hN))
    have ex : ∃ j, v m < v j := hno m hmA
    refine ⟨Nat.find ex, ?_, fun i hi => (not_lt.mp (Nat.find_min ex hi)).trans_lt (Nat.find_spec ex)⟩
    by_contra hlt
    exact absurd (Nat.find_spec ex) (not_lt.mpr (h _ (by omega)))
  obtain ⟨n1, hn1, r1⟩ := record (max (q - 1) p) (le_max_right _ _)
  obtain ⟨j, hj, r2⟩ := record (n1 + q) (by omega)
  -- the first maximum on `[0, j - q]`
  obtain ⟨m, hm, hmm⟩ := seg (j - q)
  have ex : ∃ h, h ≤ j - q ∧ ∀ i ≤ j - q, v i ≤ v h := ⟨m, hm, hmm⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  have h3 : ∀ i, i < Nat.find ex → v i < v (Nat.find ex) := by
    intro i hi
    refine lt_of_le_of_ne (h2 i (by omega)) fun he => ?_
    exact Nat.find_min ex hi ⟨by omega, fun k hk => he ▸ h2 k hk⟩
  generalize Nat.find ex = h at h1 h2 h3
  have hn1h : n1 ≤ h := by
    by_contra hlt
    exact absurd (h2 n1 (by omega)) (not_le.mpr (r1 h (by omega)))
  have hpole : 1 < v h := (not_mem_iff.mp hp).trans_le
    ((r1 p (by omega)).le.trans (h2 n1 (by omega)))
  -- the first later index carrying a top residue
  have ex2 : ∃ D, h + q + D ≤ j ∧ (h + q + D ≤ j - q ∧ v (h + q + D) = v h ∨ h + q + D = j) :=
    ⟨j - (h + q), by omega, Or.inr (by omega)⟩
  obtain ⟨d1, d2⟩ := Nat.find_spec ex2
  have d3 := fun i => Nat.find_min ex2 (m := i)
  generalize Nat.find ex2 = D at d1 d2 d3
  refine vgap hbA hx (L := q) (D := D) (h := h) (by omega) hpole (fun i _ hi => h3 i hi)
    (fun i hi => h2 i (by omega)) (fun r a b => ?_) fun i hi => ?_
  · refine lt_of_le_of_ne (h2 _ (by omega)) fun he => d3 (r - q) (by omega) ⟨by omega, Or.inl ⟨by omega, ?_⟩⟩
    rw [show h + q + (r - q) = h + r by omega]; exact he
  · rcases d2 with ⟨d0, d2⟩ | d2
    · change v i ≤ v (h + q + D); rw [d2]; exact h2 i (by omega)
    · rcases eq_or_lt_of_le hi with rfl | hi
      · exact le_rfl
      · rw [d2] at hi ⊢; exact (r2 i hi).le

end Red
end Chain
