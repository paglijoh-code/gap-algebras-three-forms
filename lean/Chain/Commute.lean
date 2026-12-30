import Chain.Basic

/-! # P1 and P3: the binomial bound and commuting sequences on a ray -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset Polynomial

section Binom
variable {κ : Type*} [Field κ] [CharZero κ]

/-- P1. The binomial system has only the zero solution. -/
lemma binom_core {L D s : ℕ} (w : ℕ → κ) (hw : ∀ r, L ≤ r → r ≤ D → w r = 0)
    (h : ∀ l, s < l → l ≤ s + L →
      ∑ r ∈ range (D + 1), (-1) ^ r * ((D + l).choose (l + r) : κ) * w r = 0) :
    ∀ r, r ≤ D → w r = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact fun r hr => hw r (Nat.zero_le _) hr
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  let c : ℕ → κ := fun r => if r ≤ D then (-1) ^ r * w r / ((D - r).factorial : κ) else 0
  let p : κ[X] := ∑ r ∈ range (M + 1), C (c r) * ∏ i ∈ Ico r M, (X + C ((i : κ) + 1))
  have hp : p.natDegree ≤ M := by
    refine natDegree_sum_le_of_forall_le _ _ fun r hr => (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_prod_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 1 fun i _ => (natDegree_X_add_C _).le).trans ?_
    simp
  have hfac : ∀ (N l r : ℕ), r ≤ N → (∏ i ∈ Ico r N, ((l : κ) + (i + 1))) * ((l + r).factorial : κ)
      = ((l + N).factorial : κ) := by
    intro N l r hr
    induction N, hr using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [prod_Ico_succ_top hn, ← add_assoc l n 1, Nat.factorial_succ]
      push_cast
      rw [← ih]; ring
  have ev : ∀ l, s < l → l ≤ s + (M + 1) → p.eval (l : κ) = 0 := by
    intro l h1 h2
    have e := h l h1 h2
    have hf : ((D + l).factorial : κ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    refine (mul_eq_zero.mp (?_ : ((D + l).factorial : κ) * p.eval (l : κ) = 0)).resolve_left hf
    have t : ∀ r, r ≤ M → ((D + l).factorial : κ) *
        (c r * ∏ i ∈ Ico r M, ((l : κ) + (i + 1))) =
        ((l + M).factorial : κ) *
          (if r ≤ D then (-1) ^ r * ((D + l).choose (l + r) : κ) * w r else 0) := by
      intro r hr
      by_cases hrD : r ≤ D
      · have a1 : ((D - r).factorial : κ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
        have a2 := Nat.choose_mul_factorial_mul_factorial (show l + r ≤ D + l by omega)
        rw [show D + l - (l + r) = D - r by omega] at a2
        have a2' : ((D + l).choose (l + r) : κ) * ((l + r).factorial : κ) * ((D - r).factorial : κ)
          = ((D + l).factorial : κ) := by exact_mod_cast a2
        simp only [c, ite_eq_left hrD]
        rw [← hfac M l r hr, ← a2']
        field_simp
      · simp [c, hrD]
    have t1 : ((D + l).factorial : κ) * p.eval (l : κ) = ((l + M).factorial : κ) *
        ∑ r ∈ range (M + 1), if r ≤ D then (-1) ^ r * ((D + l).choose (l + r) : κ) * w r else 0 := by
      rw [eval_finsetSum, mul_sum, mul_sum]
      refine sum_congr rfl fun r hr => ?_
      rw [← t r (by simp at hr; omega), eval_mul, eval_C, eval_prod]
      simp
    have t2 : ∑ r ∈ range (M + 1), (if r ≤ D then (-1) ^ r * ((D + l).choose (l + r) : κ) * w r
        else 0) = ∑ r ∈ range (D + 1), (-1) ^ r * ((D + l).choose (l + r) : κ) * w r := by
      rw [← sum_filter]
      refine sum_subset (fun r hr => by simp at hr ⊢; omega) fun r hr hr' => ?_
      rw [hw r (by simp at hr hr'; omega) (by simp at hr; omega), mul_zero]
    rw [t1, t2, e, mul_zero]
  have hp0 : p = 0 := by
    classical
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p
      ((Ioc s (s + (M + 1))).image (Nat.cast : ℕ → κ)) ?_ ?_
    · intro z hz
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hz
      exact ev l (mem_Ioc.mp hl).1 (mem_Ioc.mp hl).2
    · rw [card_image_of_injective _ Nat.cast_injective]; simp; omega
  have hc : ∀ j, j ≤ M → c (M - j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have e := congrArg (Polynomial.eval (-((M - j : ℕ) : κ))) hp0
      rw [eval_finsetSum, sum_eq_single (M - j)] at e
      · rw [eval_mul, eval_C, eval_prod, eval_zero] at e
        refine (mul_eq_zero.mp e).resolve_right (prod_ne_zero_iff.mpr fun i hi => ?_)
        have : ((i + 1 - (M - j : ℕ) : ℤ) : κ) ≠ 0 := by
          have := (mem_Ico.mp hi).1
          exact_mod_cast (by omega : (i + 1 - (M - j : ℕ) : ℤ) ≠ 0)
        intro h0; apply this
        simp only [eval_add, eval_X, eval_C] at h0
        push_cast at h0 ⊢
        linear_combination h0
      · intro r hr hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [eval_mul, eval_prod, prod_eq_zero (i := M - j - 1) (by simp; omega), mul_zero]
          simp only [eval_add, eval_X, eval_C]
          have : ((M - j : ℕ) : κ) = ((M - j - 1 : ℕ) : κ) + 1 := by
            exact_mod_cast (by omega : M - j = M - j - 1 + 1)
          rw [this]; ring
        · have := ih (M - r) (by simp at hr; omega) (by omega)
          rw [show M - (M - r) = r by simp at hr; omega] at this
          simp [this]
      · intro hn; exact absurd (by simp) hn
  intro r hr
  by_cases hrM : r ≤ M
  · have := hc (M - r) (by omega)
    rw [show M - (M - r) = r by omega] at this
    simp only [c, ite_eq_left hr] at this
    have a1 : ((D - r).factorial : κ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    simpa [a1] using this
  · exact hw r (by omega) hr

/-- A difference across a block of zeros. -/
lemma dl_pad {ι : Type*} [AddCommMonoidWithOne ι] {y : ι → κ} {n : ι} {l : ℕ} (D : ℕ)
    (h : ∀ i : ℕ, i < l → y (n + (i : ι)) = 0) :
    dl (D + l) y n = (-1) ^ l *
      ∑ r ∈ range (D + 1), (-1) ^ r * ((D + l).choose (l + r) : κ) * y (n + ((l + r : ℕ) : ι)) := by
  rw [dl_eq_sum, show D + l + 1 = l + (D + 1) by ring, sum_range_add, sum_eq_zero, zero_add, mul_sum]
  · exact sum_congr rfl fun r _ => by rw [pow_add]; ring
  · intro i hi; rw [h i (mem_range.mp hi), mul_zero]

/-- A run of zeros, a nonzero entry, and the next relevant nonzero entry cannot be too close. -/
lemma gap {q L D h : ℕ} {y : ℕ → κ} (hy : Rel q 0 y) (hLh : L ≤ h)
    (h0 : ∀ i, h ≤ i + L → i < h → y i = 0) (h1 : ∀ r, L ≤ r → r ≤ D → y (h + r) = 0)
    (ha : y (h + q + D) ≠ 0) : y h = 0 := by
  refine binom_core (L := L) (D := D) (s := 0) (fun r => y (h + r)) h1 ?_ 0 (Nat.zero_le _)
  intro l hl1 hl2
  have r := hy (h - l) (D + l) (by omega)
  simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero] at r
  rw [h0 (h - l) (by omega) (by omega), zero_mul, zero_sub, neg_eq_zero,
    show h - l + (q + (D + l)) = h + q + D by omega] at r
  have r := (mul_eq_zero.mp r).resolve_right ha
  rw [dl_pad (l := l) D fun i hi => h0 _ (by simp; omega) (by simp; omega)] at r
  have := (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ (by simp))
  rw [← this]
  refine sum_congr rfl fun r _ => ?_
  congr 2
  simp only [Nat.cast_id]; omega

/-! ### Zeros on a ray with infinite support -/

lemma dl_choose (L : ℕ) : ∀ n, dl (L + 1) (fun i : ℕ => ((i.choose L : ℕ) : κ)) n = 0 := by
  induction L with
  | zero => intro n; simp [dl_succ]
  | succ L ih =>
    intro n
    rw [dl_add (L + 1) 1, show dl 1 (fun i : ℕ => ((i.choose (L + 1) : ℕ) : κ)) =
      fun i => (-1) * ((i.choose L : ℕ) : κ) from funext fun i => by
        rw [dl_one, Nat.choose_succ_succ' i L]; push_cast; ring, dl_smul, ih, mul_zero]

lemma dl_choose' {L k : ℕ} (h : L < k) (n : ℕ) :
    dl k (fun i : ℕ => ((i.choose L : ℕ) : κ)) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show L + m + 1 = m + (L + 1) by ring, dl_add,
    show dl (L + 1) (fun i : ℕ => ((i.choose L : ℕ) : κ)) = fun _ => 0 from funext (dl_choose L)]
  rw [dl_eq_sum]; simp

/-- After a maximal run of `L` zeros the next `L+1` entries are binomial. -/
lemma after_run {q L h : ℕ} {y : ℕ → κ} (hy : Rel q 0 y) (hLh : L ≤ h) (hLq : L < q)
    (h0 : ∀ i, h ≤ i + L → i < h → y i = 0) (ha : y (h + q + L) ≠ 0) :
    ∀ r, r ≤ L → y (h + r) = ((L + r).choose L : κ) * y h := by
  let w : ℕ → κ := fun r => y (h + r) - ((L + r).choose L : κ) * y h
  have w0 : w 0 = 0 := by simp [w]
  have E : ∀ l, 0 < l → l ≤ L →
      ∑ r ∈ range (L + 1), (-1) ^ r * ((L + l).choose (l + r) : κ) * w r = 0 := by
    intro l hl1 hl2
    have r := hy (h - l) (L + l) (by omega)
    simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero] at r
    rw [h0 (h - l) (by omega) (by omega), zero_mul, zero_sub, neg_eq_zero,
      show h - l + (q + (L + l)) = h + q + L by omega] at r
    have r := (mul_eq_zero.mp r).resolve_right ha
    rw [dl_pad (l := l) L fun i hi => h0 _ (by simp; omega) (by simp; omega)] at r
    have r1 := (mul_eq_zero.mp r).resolve_left (pow_ne_zero _ (by simp))
    have r2 := dl_choose' (κ := κ) (show L < L + l by omega) (L - l)
    rw [dl_pad (l := l) L fun i hi => by
      simp only [Nat.cast_id]; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp] at r2
    have r2 := (mul_eq_zero.mp r2).resolve_left (pow_ne_zero _ (by simp))
    simp only [w, mul_sub, sum_sub_distrib]
    have e1 : ∑ r ∈ range (L + 1), (-1) ^ r * ((L + l).choose (l + r) : κ) * y (h + r) = 0 := by
      rw [← r1]
      refine sum_congr rfl fun r _ => ?_
      congr 2
      simp only [Nat.cast_id]; omega
    have e2 : ∑ r ∈ range (L + 1), (-1) ^ r * ((L + l).choose (l + r) : κ) *
        (((L + r).choose L : κ) * y h) = 0 := by
      have : ∀ r ∈ range (L + 1), (-1) ^ r * ((L + l).choose (l + r) : κ) *
        (((L + r).choose L : κ) * y h) = ((-1) ^ r * ((L + l).choose (l + r) : κ) *
          (((L - l + ((l + r : ℕ) : ℕ)).choose L : ℕ) : κ)) * y h := fun r _ => by
        rw [show L - l + (l + r) = L + r by omega]; ring
      rw [sum_congr rfl this, ← sum_mul]
      simp only [Nat.cast_id] at r2
      rw [r2, zero_mul]
    rw [e1, e2, sub_zero]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · intro r hr; obtain rfl : r = 0 := by omega
    simp
  obtain ⟨D, rfl⟩ : ∃ D, L = D + 1 := ⟨L - 1, by omega⟩
  have key := binom_core (L := D + 1) (D := D) (s := 1) (fun r => w (r + 1)) (fun r _ _ => by omega)
    (fun l hl1 hl2 => by
      have e := E (l - 1) (by omega) (by omega)
      rw [sum_range_succ', w0, mul_zero, add_zero] at e
      have : ∑ r ∈ range (D + 1), (-1) ^ r * ((D + l).choose (l + r) : κ) * w (r + 1) =
          -∑ r ∈ range (D + 1), (-1) ^ (r + 1) *
            ((D + 1 + (l - 1)).choose (l - 1 + (r + 1)) : κ) * w (r + 1) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun r _ => ?_
        rw [show D + 1 + (l - 1) = D + l by omega, show l - 1 + (r + 1) = l + r by omega]
        ring
      rw [this, e, neg_zero])
  intro r hr
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have := key (r - 1) (by omega)
    simp only [show r - 1 + 1 = r by omega, w] at this
    exact sub_eq_zero.mp this

/-- A commuting sequence with infinite support on a ray has no zeros. -/
lemma no_zeros {q : ℕ} (hq : 2 ≤ q) {y : ℕ → κ} (hy : Rel q 0 y)
    (hinf : ∀ N, ∃ n ≥ N, y n ≠ 0) : ∀ n, y n ≠ 0 := by
  classical
  intro n0 hn0
  -- starts after at least `L` zeros
  let S : ℕ → ℕ → Prop := fun L h => L ≤ h ∧ (∀ i, h ≤ i + L → i < h → y i = 0) ∧ y h ≠ 0
  have next : ∀ h L, (∀ i, h ≤ i → i < h + L → y i = 0) → ∃ h', h + L ≤ h' ∧ S L h' ∧
      ∀ i, h ≤ i → i < h' → y i = 0 := by
    intro h L hz
    have ex : ∃ n, h ≤ n ∧ y n ≠ 0 := by obtain ⟨n, a, b⟩ := hinf h; exact ⟨n, a, b⟩
    obtain ⟨h1, h2⟩ := Nat.find_spec ex
    have h3 : ∀ i, h ≤ i → i < Nat.find ex → y i = 0 := fun i a b => by
      by_contra hne; exact Nat.find_min ex b ⟨a, hne⟩
    have h4 : h + L ≤ Nat.find ex := by
      by_contra hlt; exact h2 (hz _ h1 (by omega))
    exact ⟨_, h4, ⟨by omega, fun i a b => h3 i (by omega) b, h2⟩, h3⟩
  have bound : ∀ L h, S L h → L < q := by
    intro L h ⟨h1, h2, h3⟩
    by_contra hL
    have ex : ∃ D, y (h + q + D) ≠ 0 := by
      obtain ⟨n, a, b⟩ := hinf (h + q); exact ⟨n - (h + q), by rwa [Nat.add_sub_cancel' a]⟩
    refine h3 (gap (L := q) hy (by omega) (fun i a b => h2 i (by omega) b) (fun r a b => ?_)
      (Nat.find_spec ex))
    by_contra hne
    exact Nat.find_min ex (m := r - q) (by omega) (by rwa [show h + q + (r - q) = h + r by omega])
  -- a maximal `L`
  have ex1 : ∃ L, 1 ≤ L ∧ (∃ h, S L h) ∧ ∀ h, ¬ S (L + 1) h := by
    obtain ⟨h1, -, hs, -⟩ := next n0 1 (fun i a b => by rwa [show i = n0 by omega])
    let P : ℕ → Prop := fun L => ∃ h, S L h
    have hP : P (Nat.findGreatest P q) := Nat.findGreatest_spec (m := 1) (by omega) ⟨h1, hs⟩
    refine ⟨Nat.findGreatest P q, Nat.le_findGreatest (by omega) ⟨h1, hs⟩, hP, fun h hh => ?_⟩
    have := Nat.le_findGreatest (P := P) (bound _ _ hh).le ⟨h, hh⟩
    omega
  obtain ⟨L, hL, ⟨h, hh⟩, hmax⟩ := ex1
  have hLq := bound _ _ hh
  have zer : ∀ h, S L h → ∀ i, i < L → y (h + q + i) = 0 := by
    intro h hh i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      by_contra hne
      exact hh.2.2 (gap hy hh.1 hh.2.1 (fun r a b => by omega) hne)
  have step : ∀ h, S L h → S L (h + q + L) := by
    intro h hh
    refine ⟨by omega, fun i a b => ?_, fun h0 => ?_⟩
    · have := zer h hh (i - (h + q)) (by omega)
      rwa [show h + q + (i - (h + q)) = i by omega] at this
    · obtain ⟨h', -, hs, -⟩ := next (h + q) (L + 1) fun i a b => by
        rcases Nat.lt_or_ge i (h + q + L) with c | c
        · have := zer h hh (i - (h + q)) (by omega)
          rwa [show h + q + (i - (h + q)) = i by omega] at this
        · rwa [show i = h + q + L by omega]
      exact hmax h' hs
  have form : ∀ r, r ≤ q → ∀ h, S L h → y (h + r) = ((L + r).choose L : κ) * y h := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr h hh
      by_cases hrL : r ≤ L
      · exact after_run hy hh.1 hLq hh.2.1 (step h hh).2.2 r hrL
      obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have e := hy (h + r) 1 le_rfl
      simp only [Nat.cast_id, Pi.zero_apply, zero_mul, add_zero, dl_one] at e
      have i0 := ih r (by omega) (by omega) h hh
      have i1 := ih (r - L) (by omega) (by omega) _ (step h hh)
      have i2 := ih (r - L + 1) (by omega) (by omega) _ (step h hh)
      rw [show h + q + L + (r - L) = h + r + q by omega, show L + (r - L) = r by omega] at i1
      rw [show h + q + L + (r - L + 1) = h + r + q + 1 by omega,
        show L + (r - L + 1) = r + 1 by omega] at i2
      rw [show h + r + (q + 1) = h + r + q + 1 by ring, i1, i2, i0] at e
      have hY := (step h hh).2.2
      have hh0 := hh.2.2
      -- binomial recurrences
      have b1 : ((r + 1).choose L : κ) * ((r : κ) + 1 - L) = (r.choose L : κ) * (r + 1) := by
        have := Nat.choose_mul_succ_eq r L
        have h2 : ((r.choose L * (r + 1) : ℕ) : κ) = (((r + 1).choose L * (r + 1 - L) : ℕ) : κ) := by
          rw [this]
        push_cast [Nat.cast_sub (show L ≤ r + 1 by omega)] at h2
        linear_combination -h2
      have b2 : ((L + r + 1).choose L : κ) * ((r : κ) + 1) = ((L + r).choose L : κ) * (L + r + 1) := by
        have := Nat.choose_mul_succ_eq (L + r) L
        have h2 : (((L + r).choose L * (L + r + 1) : ℕ) : κ)
            = (((L + r + 1).choose L * (L + r + 1 - L) : ℕ) : κ) := by rw [this]
        rw [show L + r + 1 - L = r + 1 by omega] at h2
        push_cast at h2
        linear_combination -h2
      have c1 : ((r + 1).choose L : κ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have r1 : (r : κ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      rw [← add_assoc, ← add_assoc]
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero c1 r1) hY) ?_
      linear_combination (r + 1) * e
        + ((L + r).choose L : κ) * y h * y (h + q + L) * b1
        - ((r + 1).choose L : κ) * y h * y (h + q + L) * b2
  have := form q le_rfl h hh
  rw [show h + q = h + q + 0 from rfl, zer h hh 0 (by omega)] at this
  exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos (by omega)).ne') hh.2.2 this.symm

end Binom
end Chain
