import Chain.Basic

/-! # S1: a chain with a rational tail is a model -/

set_option linter.unusedSectionVars false

namespace Chain
open Polynomial Filter

section LT
variable {F : Type*} [Field F] [CharZero F]

/-- Eventually `f n = P n / Q n` with `Q` monic of degree `m`, `deg P ≤ m + d`, and `c` the
coefficient of `P` at `m + d` (possibly zero). -/
def LT (f : ℕ → F) (d : ℤ) (c : F) : Prop :=
  ∃ (P Q : F[X]) (m e : ℕ), (e : ℤ) = m + d ∧ Q.Monic ∧ Q.natDegree = m ∧ P.natDegree ≤ e ∧
    P.coeff e = c ∧ ∀ᶠ n : ℕ in atTop, f n * Q.eval (n : F) = P.eval (n : F)

lemma ev_ne {Q : F[X]} (hQ : Q ≠ 0) : ∀ᶠ n : ℕ in atTop, Q.eval (n : F) ≠ 0 := by
  classical
  have hf : {n : ℕ | Q.eval (n : F) = 0}.Finite :=
    (Q.roots.toFinset.finite_toSet.preimage Nat.cast_injective.injOn).subset fun n hn => by
      simpa [hQ] using hn
  rw [← Nat.cofinite_eq_atTop]
  exact hf.eventually_cofinite_notMem

lemma poly_ext {P Q : F[X]} (h : ∀ᶠ n : ℕ in atTop, P.eval (n : F) = Q.eval (n : F)) : P = Q := by
  by_contra hne
  obtain ⟨n, h1, h2⟩ := (h.and (ev_ne (sub_ne_zero.mpr hne))).exists
  exact h2 (by simp [h1])

lemma LT.congr {f g : ℕ → F} {d : ℤ} {c : F} (h : LT f d c) (hfg : ∀ᶠ n in atTop, f n = g n) :
    LT g d c := by
  obtain ⟨P, Q, m, e, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨P, Q, m, e, h1, h2, h3, h4, h5, by filter_upwards [h6, hfg] with n a b; rw [← b, a]⟩

lemma LT.const (c : F) : LT (fun _ => c) 0 c :=
  ⟨C c, 1, 0, 0, by simp, monic_one, by simp, by simp, by simp, by simp⟩

lemma LT.mul {f g : ℕ → F} {d d' : ℤ} {c c' : F} (h : LT f d c) (h' : LT g d' c') :
    LT (fun n => f n * g n) (d + d') (c * c') := by
  obtain ⟨P, Q, m, e, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨P', Q', m', e', h1', h2', h3', h4', h5', h6'⟩ := h'
  refine ⟨P * P', Q * Q', m + m', e + e', by push_cast; omega, h2.mul h2',
    by rw [h2.natDegree_mul h2', h3, h3'], natDegree_mul_le_of_le h4 h4',
    by rw [coeff_mul_add_eq_of_natDegree_le h4 h4', h5, h5'], ?_⟩
  filter_upwards [h6, h6'] with n a b
  rw [eval_mul, eval_mul, ← a, ← b]; ring

lemma LT.smul {f : ℕ → F} {d : ℤ} {c : F} (a : F) (h : LT f d c) :
    LT (fun n => a * f n) d (a * c) := by
  simpa using (LT.const a).mul h

lemma LT.add {f g : ℕ → F} {d : ℤ} {c c' : F} (h : LT f d c) (h' : LT g d c') :
    LT (fun n => f n + g n) d (c + c') := by
  obtain ⟨P, Q, m, e, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨P', Q', m', e', h1', h2', h3', h4', h5', h6'⟩ := h'
  have hQ : Q.coeff m = 1 := by rw [← h3]; exact h2
  have hQ' : Q'.coeff m' = 1 := by rw [← h3']; exact h2'
  have he : e + m' = e' + m := by omega
  refine ⟨P * Q' + P' * Q, Q * Q', m + m', e + m', by push_cast; omega, h2.mul h2',
    by rw [h2.natDegree_mul h2', h3, h3'], ?_, ?_, ?_⟩
  · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le h4 h3'.le)
      (he ▸ natDegree_mul_le_of_le h4' h3.le)
  · rw [coeff_add, coeff_mul_add_eq_of_natDegree_le h4 h3'.le, he,
      coeff_mul_add_eq_of_natDegree_le h4' h3.le, h5, h5', hQ, hQ']; ring
  · filter_upwards [h6, h6'] with n a b
    rw [eval_add, eval_mul, eval_mul, eval_mul, ← a, ← b]; ring

omit [CharZero F] in
lemma LT.mono {f : ℕ → F} {d d' : ℤ} {c : F} (h : LT f d c) (hd : d < d') : LT f d' 0 := by
  obtain ⟨P, Q, m, e, h1, h2, h3, h4, h5, h6⟩ := h
  have : e < (m + d').toNat := by omega
  exact ⟨P, Q, m, (m + d').toNat, by omega, h2, h3, by omega,
    coeff_eq_zero_of_natDegree_lt (by omega), h6⟩

lemma LT.unique {f : ℕ → F} {d : ℤ} {c c' : F} (h : LT f d c) (h' : LT f d c') : c = c' := by
  obtain ⟨P, Q, m, e, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨P', Q', m', e', h1', h2', h3', h4', h5', h6'⟩ := h'
  have hQ : Q.coeff m = 1 := by rw [← h3]; exact h2
  have hQ' : Q'.coeff m' = 1 := by rw [← h3']; exact h2'
  have he : e + m' = e' + m := by omega
  have key : P * Q' = P' * Q := poly_ext (by
    filter_upwards [h6, h6'] with n a b
    rw [eval_mul, eval_mul, ← a, ← b]; ring)
  have := congrArg (fun p : F[X] => p.coeff (e + m')) key
  rwa [coeff_mul_add_eq_of_natDegree_le h4 h3'.le, he, coeff_mul_add_eq_of_natDegree_le h4' h3.le,
    h5, h5', hQ, hQ', mul_one, mul_one] at this

/-- A rational tail is eventually zero or has a leading term. -/
lemma LT.exists {f : ℕ → F} {P Q : F[X]} (hQ : Q ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, f n * Q.eval (n : F) = P.eval (n : F)) :
    (∀ᶠ n in atTop, f n = 0) ∨ ∃ d c, c ≠ 0 ∧ LT f d c := by
  by_cases hP : P = 0
  · left
    filter_upwards [h, ev_ne hQ] with n a b
    simpa [hP, b] using a
  · right
    have hl : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    refine ⟨P.natDegree - Q.natDegree, P.leadingCoeff * Q.leadingCoeff⁻¹,
      mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (inv_ne_zero hl),
      P * C Q.leadingCoeff⁻¹, Q * C Q.leadingCoeff⁻¹, Q.natDegree, P.natDegree, by ring,
      monic_mul_leadingCoeff_inv hQ, ?_, natDegree_mul_C_le _ _, by simp, ?_⟩
    · exact natDegree_mul_C (inv_ne_zero hl)
    · filter_upwards [h] with n a
      rw [eval_mul, eval_mul, ← a]; ring

omit [CharZero F] in
lemma taylor_sub {P : F[X]} {e : ℕ} (s : F) (h : P.natDegree ≤ e + 1) :
    (taylor s P - P).natDegree ≤ e ∧ (taylor s P - P).coeff e = s * (e + 1) * P.coeff (e + 1) := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have h0 : (hasseDeriv n P).natDegree < 1 := by
      have := natDegree_hasseDeriv_le P n; omega
    rw [coeff_sub, taylor_coeff, eval_eq_sum_range' h0]
    simp [hasseDeriv_coeff]
  · have h0 : (hasseDeriv e P).natDegree < 2 := by
      have := natDegree_hasseDeriv_le P e; omega
    rw [coeff_sub, taylor_coeff, eval_eq_sum_range' h0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff]
    have : (1 + e).choose e = e + 1 := by rw [add_comm]; simp
    rw [this, add_comm 1 e]
    simp
    ring

/-- `D_s f n = f n - f (n + s)` lowers the order by one. -/
lemma LT.step {f : ℕ → F} {d : ℤ} {c : F} (h : LT f d c) (s : ℕ) :
    LT (fun n => f n - f (n + s)) (d - 1) (-(s * d * c)) := by
  obtain ⟨P, Q, m, e, h1, h2, h3, h4, h5, h6⟩ := h
  have p1 : (P * X).natDegree ≤ e + 1 := natDegree_mul_le_of_le h4 natDegree_X_le
  have q1 : (Q * X).natDegree ≤ m + 1 := natDegree_mul_le_of_le h3.le natDegree_X_le
  have q2 : (Q * X).Monic := h2.mul monic_X
  have q3 : (Q * X).natDegree = m + 1 := by rw [h2.natDegree_mul monic_X, h3, natDegree_X]
  have cp : (P * X).coeff (e + 1) = c := by rw [coeff_mul_X, h5]
  have cq : (Q * X).coeff (m + 1) = 1 := by rw [coeff_mul_X, ← h3]; exact h2
  have h7 : ∀ᶠ n : ℕ in atTop, f n * (Q * X).eval (n : F) = (P * X).eval (n : F) := by
    filter_upwards [h6] with n a
    rw [eval_mul, eval_mul, ← a]; ring
  generalize P * X = P' at *
  generalize Q * X = Q' at *
  obtain ⟨tp, tp'⟩ := taylor_sub (s : F) p1
  obtain ⟨tq, tq'⟩ := taylor_sub (s : F) q1
  have he : e + 1 + m = e + (m + 1) := by ring
  refine ⟨P' * (taylor (s : F) Q' - Q') - (taylor (s : F) P' - P') * Q', Q' * taylor (s : F) Q',
    (m + 1) + (m + 1), e + 1 + m, by push_cast; omega, q2.mul ?_, ?_, ?_, ?_, ?_⟩
  · rw [Monic, leadingCoeff_taylor]; exact q2
  · rw [q2.natDegree_mul (by rw [Monic, leadingCoeff_taylor]; exact q2), natDegree_taylor, q3]
  · exact natDegree_sub_le_of_le (natDegree_mul_le_of_le p1 tq)
      (he ▸ natDegree_mul_le_of_le tp q1) |>.trans (by simp)
  · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le p1 tq, he,
      coeff_mul_add_eq_of_natDegree_le tp q1, cp, cq, tp', tq', cp, cq]
    have : (d : F) = (e : F) - m := by
      have : (e : ℤ) - m = d := by omega
      rw [← this]; push_cast; ring
    rw [this]; ring
  · filter_upwards [h7, (tendsto_add_atTop_nat s).eventually h7] with n a b
    push_cast at b
    simp only [eval_mul, eval_sub, taylor_eval]
    rw [← a, ← b]; ring

/-- The factor `(-1)^k d (d-1) ⋯ (d-k+1)`. -/
def ph (d : F) (k : ℕ) : F := ∏ i ∈ Finset.range k, (-(d - i))

lemma LT.dl {f : ℕ → F} {d : ℤ} {c : F} (h : LT f d c) (k : ℕ) :
    LT (dl k f) (d - k) (ph (d : F) k * c) := by
  induction k with
  | zero => simpa [ph] using h
  | succ k ih =>
    have := ih.step 1
    have e1 : (fun n => Chain.dl k f n - Chain.dl k f (n + 1)) = Chain.dl (k + 1) f := by
      funext n; rw [dl_succ]
    rw [e1] at this
    convert this using 1
    · push_cast; ring
    · rw [ph, Finset.prod_range_succ, ← ph]; push_cast; ring

omit [CharZero F] in
lemma ph_ne {d : ℤ} [CharZero F] (hd : d < 0) (k : ℕ) : ph (d : F) k ≠ 0 := by
  rw [ph, Finset.prod_ne_zero_iff]
  intro i _ h
  have : ((d - i : ℤ) : F) = 0 := by push_cast; exact neg_eq_zero.mp h
  have := Int.cast_eq_zero.mp this
  omega

omit [CharZero F] in
lemma ph_add (q k : ℕ) :
    ph (1 - (q : F)) (q + k) = (-1) ^ 0 * ph (1 - (q : F)) k * rf ((k : F) + q - 1) q := by
  rw [add_comm, ph, Finset.prod_range_add, ← ph, rf]
  simp only [pow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast; ring

end LT

section Constant
variable {K : Type*} [Field K] [CharZero K] {q : ℕ} {b : ℕ → K}

omit [CharZero K] in
lemma dl_const (c : K) (k n : ℕ) : dl (k + 1) (fun _ : ℕ => c) n = 0 := by
  induction k generalizing n with
  | zero => simp [dl_succ]
  | succ k ih => rw [dl_succ, ih, ih, sub_zero]

omit [CharZero K] in
/-- A sequence killed by some `Δ^(k+1)` on `[1, ∞)` and eventually equal to `c` equals `c` there. -/
lemma const_of_dl {f : ℕ → K} {c : K} (hc : ∀ᶠ n in atTop, f n = c) (k : ℕ)
    (h : ∀ n, 1 ≤ n → dl (k + 1) f n = 0) : ∀ n, 1 ≤ n → f n = c := by
  have descend : ∀ (g : ℕ → K) (a : K), (∀ᶠ n in atTop, g n = a) →
      (∀ n, 1 ≤ n → g n - g (n + 1) = 0) → ∀ n, 1 ≤ n → g n = a := by
    intro g a hg h0 n hn
    have : ∀ m, g (n + m) = g n := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [← ih]; exact (sub_eq_zero.mp (h0 (n + m) (by omega))).symm
    obtain ⟨N, hN⟩ := eventually_atTop.mp hg
    rw [← this N]; exact hN _ (by omega)
  induction k with
  | zero => exact descend f c hc fun n hn => by rw [← h n hn, dl_succ]; rfl
  | succ k ih =>
    refine ih (descend _ 0 ?_ fun n hn => by rw [← h n hn, dl_succ (k + 1)])
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dl_congr (g := fun _ => c) (k + 1) n fun i _ => hN _ (by simp; omega)]
    exact dl_const c k n

omit [CharZero K] in
lemma IsChain.const_tail (hb : IsChain q b) {c : K} (hc : ∀ᶠ n in atTop, b n = c) :
    ∀ n, 1 ≤ n → b n = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  refine const_of_dl hc N fun n hn => ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hb.skew, dl_congr (g := fun _ => c) (m + 1) (N + 1) fun i _ => hN _ (by simp; omega),
    dl_const, neg_zero]

end Constant

theorem model_of_rational {K : Type*} [Field K] [CharZero K] {q : ℕ} {b : ℕ → K}
    {F : Type*} [Field F] [Algebra K F] (hq : 2 ≤ q) (hb : IsChain q b)
    (P Q : F[X]) (hQ : Q ≠ 0)
    (h : ∀ᶠ j : ℕ in atTop, algebraMap K F (b j) * Q.eval (j : F) = P.eval (j : F)) :
    IsModel q b := by
  have inj := (algebraMap K F).injective
  have : CharZero F := charZero_of_injective_algebraMap inj
  refine ⟨hb.zero, ?_⟩
  set f : ℕ → F := fun j => algebraMap K F (b j) with hf
  -- (R) in difference form
  have R : ∀ k : ℕ, 1 ≤ k → (fun j => -1 * (f j * (dl k f j - dl k f (j + q)))
      + dl k f j * (f j - f (j + (q + k)))) =
      fun j => -algebraMap K F (b k) * dl (q + k) f j := by
    intro k hk
    funext j
    have := congrArg (algebraMap K F) (hb.rel j k hk)
    simp only [map_add, map_sub, map_mul, map_zero, Nat.cast_id, ← dl_map] at this
    simp only [hf]
    linear_combination this
  -- constant tails
  have const : ∀ c : F, (∀ᶠ n in atTop, f n = c) → ∃ c : K, ∀ j, 1 ≤ j → b j = c := by
    intro c hc
    obtain ⟨N, hN⟩ := eventually_atTop.mp hc
    refine ⟨b N, hb.const_tail ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact inj ((hN n hn).trans (hN N le_rfl).symm)
  have L : ∀ {d : ℤ} {c : F}, LT f d c → ∀ k : ℕ, 1 ≤ k →
      LT (fun j => -algebraMap K F (b k) * dl (q + k) f j) (2 * d - k - 1)
        (-(c ^ 2 * ph (d : F) k * k * (q + d))) := by
    intro d c hd k hk
    rw [← R k hk]
    have h1 := (hd.mul ((hd.dl k).step q)).smul (-1)
    have h2 := (hd.dl k).mul (hd.step (q + k))
    have e1 : d + (d - k - 1) = 2 * d - k - 1 := by ring
    have e2 : d - k + (d - 1) = 2 * d - k - 1 := by ring
    rw [e1] at h1; rw [e2] at h2
    convert h1.add h2 using 1
    push_cast; ring
  have Rt : ∀ {d : ℤ} {c : F}, LT f d c → ∀ k : ℕ,
      LT (fun j => -algebraMap K F (b k) * dl (q + k) f j) (d - q - k)
        (-algebraMap K F (b k) * (ph (d : F) (q + k) * c)) := by
    intro d c hd k
    have := (hd.dl (q + k)).smul (-algebraMap K F (b k))
    convert this using 1
    push_cast; ring
  rcases LT.exists hQ h with h0 | ⟨d, c, hc, hd⟩
  · obtain ⟨c, hc⟩ := const 0 h0
    exact ⟨c, Or.inr (Or.inl hc)⟩
  rcases lt_trichotomy d (1 - q) with hlt | heq | hgt
  · refine ⟨0, Or.inl fun k hk => ?_⟩
    have := (Rt hd k).unique ((L hd k hk).mono (by omega))
    have hp : ph (d : F) (q + k) ≠ 0 := ph_ne (by omega) _
    have : algebraMap K F (b k) = 0 := by simpa [hp, hc] using this
    exact inj (by rw [this, map_zero])
  · -- the Witt row
    have key : ∀ k : ℕ, 1 ≤ k → algebraMap K F (b k) * rf ((k : F) + q - 1) q = c * k := by
      intro k hk
      have h1 := L hd k hk
      have e : 2 * d - k - 1 = d - q - k := by omega
      rw [e] at h1
      have h2 := (Rt hd k).unique h1
      have hdF : (d : F) = 1 - q := by rw [heq]; push_cast; ring
      have hp : ph (d : F) k ≠ 0 := ph_ne (by omega) _
      rw [hdF] at h2 hp
      rw [ph_add] at h2
      refine mul_left_cancel₀ (mul_ne_zero hp hc) ?_
      linear_combination -h2
    have rfn : ∀ k : ℕ, 1 ≤ k → rf ((k : K) + q - 1) q ≠ 0 := by
      intro k hk
      rw [rf, Finset.prod_ne_zero_iff]
      intro i _ h
      have : ((k + q - 1 + i : ℤ) : K) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      omega
    have mrf : ∀ k : ℕ, algebraMap K F (rf ((k : K) + q - 1) q) = rf ((k : F) + q - 1) q := by
      intro k; simp [rf]
    refine ⟨b 1 * rf (((1 : ℕ) : K) + q - 1) q, Or.inr (Or.inr fun k hk => ?_)⟩
    rw [eq_div_iff (rfn k hk)]
    apply inj
    have h1 := key 1 le_rfl
    simp only [map_mul, mrf, map_natCast]
    rw [key k hk, h1]; simp
  · by_cases hd0 : d = 0
    · subst hd0
      -- `f = c + g` with `g` of negative order
      have hg0 : LT (fun j => f j + -c) 0 0 := by simpa using hd.add (LT.const (-c))
      have hgr : ∀ᶠ j : ℕ in atTop, (f j + -c) * Q.eval (j : F) = (P - C c * Q).eval (j : F) := by
        filter_upwards [h] with n a
        rw [eval_sub, eval_mul, eval_C, ← a]; ring
      rcases LT.exists hQ hgr with h0 | ⟨r, a, ha, hr⟩
      · obtain ⟨c', hc'⟩ := const c (by filter_upwards [h0] with n a; exact add_neg_eq_zero.mp a)
        exact ⟨c', Or.inr (Or.inl hc')⟩
      exfalso
      have hr0 : r < 0 := by
        rcases lt_trichotomy r 0 with h | h | h
        · exact h
        · subst h; exact absurd (hr.unique hg0) ha
        · exact absurd (hr.unique (hg0.mono h)) ha
      set g : ℕ → F := fun j => f j + -c with hg
      have dg : ∀ k j, dl (k + 1) g j = dl (k + 1) f j := by
        intro k j
        rw [hg, dl_fadd, dl_const, add_zero]
      have h1 : LT (fun j => -c * (dl 1 g j - dl 1 g (j + q))) (r - 2)
          (-c * -(q * ((r - 1 : ℤ) : F) * (ph (r : F) 1 * a))) := by
        have := ((hr.dl 1).step q).smul (-c)
        have e : r - ((1 : ℕ) : ℤ) - 1 = r - 2 := by push_cast; ring
        rw [e] at this
        simpa using this
      have h2 : LT (fun j => -1 * (g j * (dl 1 g j - dl 1 g (j + q)))) (r - 2) 0 :=
        ((hr.mul ((hr.dl 1).step q)).smul (-1)).mono (by push_cast; omega)
      have h3 : LT (fun j => dl 1 g j * (g j - g (j + (q + 1)))) (r - 2) 0 :=
        ((hr.dl 1).mul (hr.step (q + 1))).mono (by push_cast; omega)
      have h4 : LT (fun j => algebraMap K F (b 1) * dl (q + 1) g j) (r - 2) 0 :=
        ((hr.dl (q + 1)).smul _).mono (by push_cast; omega)
      have h5 := ((h1.add h2).add h3).add h4
      have h6 : LT (fun _ : ℕ => (0 : F)) (r - 2) 0 := by
        have := h4.smul 0
        simpa using this
      have h7 := h5.congr (g := fun _ => 0) (Eventually.of_forall fun j => by
        have := congrFun (R 1 le_rfl) j
        rw [dg q j, dg 0 j, dg 0 (j + q)]
        simp only [hg]
        linear_combination this)
      have h8 := h7.unique h6
      have hrF : (r : F) ≠ 0 := by exact_mod_cast hr0.ne
      have hrF' : (r : F) - 1 ≠ 0 := by
        have : ((r - 1 : ℤ) : F) ≠ 0 := by exact_mod_cast (by omega : r - 1 ≠ 0)
        simpa using this
      have hqF : (q : F) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have : c * q * (r - 1) * r * a = 0 := by
        simp only [ph, Finset.prod_range_one] at h8
        push_cast at h8
        linear_combination -h8
      simp [hc, hqF, hrF, hrF', ha] at this
    · exfalso
      have h1 := (L hd 1 le_rfl).unique ((Rt hd 1).mono (by push_cast; omega))
      have hdF : (d : F) ≠ 0 := by exact_mod_cast hd0
      have hqd : (q : F) + d ≠ 0 := by
        have : ((q + d : ℤ) : F) ≠ 0 := by exact_mod_cast (by omega : (q : ℤ) + d ≠ 0)
        simpa using this
      simp [ph, hc, hdF, hqd] at h1

end Chain
