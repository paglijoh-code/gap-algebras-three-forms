import Chain.Tail
import Chain.Commute

/-! # P6: finitely many poles make the row eventually rational -/

namespace Chain
open Finset Polynomial Filter

variable {κ : Type*} [Field κ] [CharZero κ]

/-- Functions on `ℕ` given by a polynomial. -/
def EP (f : ℕ → κ) : Prop := ∃ P : κ[X], ∀ n : ℕ, f n = P.eval (n : κ)

namespace EP
variable {f g : ℕ → κ}
omit [CharZero κ]

lemma mul (hf : EP f) (hg : EP g) : EP fun n => f n * g n := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simp only [eval_mul, hP, hQ]⟩

lemma sub (hf : EP f) (hg : EP g) : EP fun n => f n - g n := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun n => by simp only [eval_sub, hP, hQ]⟩

lemma const (c : κ) : EP fun _ => c := ⟨C c, fun n => by simp⟩

lemma id : EP fun n => (n : κ) := ⟨X, fun n => by simp⟩

lemma shift (hf : EP f) (m : ℕ) : EP fun n => f (n + m) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P.comp (X + C (m : κ)), fun n => by simp [hP]⟩

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → κ} (h : ∀ i ∈ s, EP (F i)) :
    EP fun n => ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    obtain ⟨P, hP⟩ := h a (mem_insert_self _ _)
    obtain ⟨Q, hQ⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    exact ⟨P + Q, fun n => by simp only [sum_insert ha, eval_add, hP, ← hQ]⟩

end EP

lemma EP.choose (i : ℕ) : EP fun n => (n.choose i : κ) := by
  refine ⟨C ((i.factorial : κ)⁻¹) * descPochhammer κ i, fun n => ?_⟩
  have : (i.factorial : κ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; field_simp

lemma EP.ne {f : ℕ → κ} (hf : EP f) (h : ∃ n, f n ≠ 0) : ∀ᶠ n in atTop, f n ≠ 0 := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨n, hn⟩ := h
  have : P ≠ 0 := by rintro rfl; exact hn (by simp [hP])
  filter_upwards [ev_ne this] with n hn
  rwa [hP]

lemma EP.ext {f g : ℕ → κ} (hf : EP f) (hg : EP g) (h : ∃ᶠ n in atTop, f n = g n) (n : ℕ) :
    f n = g n := by
  by_contra hne
  have := (hf.sub hg).ne ⟨n, sub_ne_zero.mpr hne⟩
  obtain ⟨m, h1, h2⟩ := (h.and_eventually this).exists
  exact h2 (sub_eq_zero.mpr h1)

/-- A periodic rational function is constant. -/
lemma periodic_ratio {q : ℕ} (hq : 1 ≤ q) {P S : ℕ → κ} (hP : EP P) (hS : EP S)
    (hS0 : ∃ n, S n ≠ 0) (h : ∀ n, P (n + q) * S n = P n * S (n + q)) :
    ∃ γ, ∀ n, P n = γ * S n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hS.ne hS0)
  refine ⟨P N / S N, hP.ext ((EP.const _).mul hS) (frequently_atTop.mpr fun m => ?_)⟩
  have key : ∀ j : ℕ, P (N + j * q) = P N / S N * S (N + j * q) := by
    intro j
    induction j with
    | zero => have := hN N le_rfl; simp only [zero_mul, add_zero]; field_simp
    | succ j ih =>
      have e := h (N + j * q)
      rw [ih, show N + j * q + q = N + (j + 1) * q by ring] at e
      refine mul_right_cancel₀ (hN (N + j * q) (by omega)) ?_
      rw [e]; ring
  exact ⟨N + m * q, by nlinarith [Nat.le_mul_of_pos_right m hq], key m⟩

/-- A nonzero polynomial is not geometric unless the ratio is one. -/
lemma not_geometric {f : ℕ → κ} (hf : EP f) (h0 : ∃ n, f n ≠ 0) {ρ : κ}
    (h : ∀ n, f (n + 1) = ρ * f n) : ρ = 1 := by
  obtain ⟨P, hP⟩ := hf
  have hP0 : P ≠ 0 := by rintro rfl; obtain ⟨n, hn⟩ := h0; exact hn (by simp [hP])
  have e : taylor 1 P = C ρ * P := poly_ext (Eventually.of_forall fun n => by
    have := h n
    rw [hP, hP] at this
    rw [taylor_eval, eval_mul, eval_C, ← this]; push_cast; rfl)
  have l := congrArg (fun p : κ[X] => p.coeff P.natDegree) e
  have l2 : (taylor 1 P).coeff P.natDegree = P.leadingCoeff := by
    have := leadingCoeff_taylor (r := (1 : κ)) (f := P)
    rwa [leadingCoeff, natDegree_taylor] at this
  simp only [l2, coeff_C_mul, coeff_natDegree] at l
  exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hP0) (by rw [← l, one_mul])

/-- The ratio of consecutive difference polynomials is linear. -/
lemma linear_ratio {f g : ℕ → κ} (hf : EP f) (hg : EP g) (hf0 : ∃ n, f n ≠ 0) (hg0 : ∃ n, g n ≠ 0)
    (hfg : ∀ n, g n = f n - f (n + 1)) {γ : κ}
    (h : ∀ n, (g n - g (n + 1)) * f (n + 1) = γ * (g n * g (n + 1))) :
    ∃ d σ : κ, d ≠ 0 ∧ ∀ n : ℕ, d * f n = -((n + σ) * g n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.ne hg0)
  have key : ∀ j : ℕ, f (N + j) = (f N / g N - (1 - γ) * j) * g (N + j) := by
    intro j
    induction j with
    | zero => have := hN N le_rfl; simp only [add_zero]; push_cast; field_simp; ring
    | succ j ih =>
      have e := h (N + j)
      have e2 := hfg (N + j)
      refine mul_right_cancel₀ (hN (N + j) (by omega)) ?_
      rw [← add_assoc]
      push_cast
      linear_combination e + g (N + j + 1) * ih + g (N + j + 1) * e2
  have all : ∀ n : ℕ, f n = (f N / g N + (1 - γ) * N - (1 - γ) * n) * g n := by
    refine hf.ext (((EP.const _).sub ((EP.const _).mul EP.id)).mul hg)
      (Eventually.frequently (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [key]; push_cast; ring
  by_cases hδ : 1 - γ = 0
  · exfalso
    simp only [hδ, zero_mul, add_zero, sub_zero] at all
    set r := f N / g N
    have hr : r ≠ 0 := by
      rintro h0; obtain ⟨n, hn⟩ := hf0; exact hn (by rw [all, h0, zero_mul])
    have := not_geometric hf hf0 (ρ := 1 - r⁻¹) fun n => by
      have a := all n
      rw [hfg] at a
      field_simp
      linear_combination a
    simp [hr] at this
  · refine ⟨(1 - γ)⁻¹, -((1 - γ)⁻¹ * (f N / g N) + N), inv_ne_zero hδ, fun n => ?_⟩
    rw [all n]
    generalize f N / g N = r
    field_simp
    ring

/-- Consecutive linear ratios form progressions. -/
lemma ratio_step {f f' g : ℕ → κ} (hf : EP f) (hf0 : ∃ n, f n ≠ 0)
    (hfg : ∀ n, g n = f n - f (n + 1)) (hff : ∀ n, f n = f' n - f' (n + 1)) {d σ d' σ' : κ}
    (hd : d ≠ 0) (h : ∀ n : ℕ, d * f n = -((n + σ) * g n))
    (h' : ∀ n : ℕ, d' * f' n = -((n + σ') * f n)) : d' = d + 1 ∧ σ' = σ - 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.ne hf0)
  have key : ∀ n : ℕ, N ≤ n → ((n : κ) + σ' + d') * (n + σ) = (n + 1 + σ') * (n + σ + d) := by
    intro n hn
    have a := h n
    have b := h' n
    have c := h' (n + 1)
    have e := hff n
    rw [hfg] at a
    push_cast at c
    refine mul_right_cancel₀ (hN n hn) ?_
    linear_combination (n + 1 + σ') * (-a) + (n + σ) * (d' * e + b - c)
  have k1 := key N le_rfl
  have k2 := key (N + 1) (by omega)
  push_cast at k2
  have e1 : d' = d + 1 := by linear_combination k2 - k1
  refine ⟨e1, mul_left_cancel₀ hd ?_⟩
  subst e1
  linear_combination -k1

/-- P6 over the residue field. -/
theorem rational_of_finite {q : ℕ} (hq : 1 ≤ q) {h x : ℤ → κ} {β : ℕ → κ} {L M s : ℕ}
    (h0 : h 0 ≠ 0) (hneg : ∀ n < 0, h n = 0) (hpos : ∀ n : ℤ, s < n → h n = 0)
    (hx : ∀ (n : ℤ) (k : ℕ), n ≤ -L → 1 ≤ k → M ≤ n + k →
      x n * dl k h (n + q) - dl k h n * x (n + (q + k : ℕ)) + β k * dl (q + k) h n = 0) :
    ∃ P Q : κ[X], Q ≠ 0 ∧ ∀ᶠ j : ℕ in atTop, β j * Q.eval (j : κ) = P.eval (j : κ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → κ, ∀ l k, T l k = dl k h (-(l : ℤ)) := ⟨_, fun _ _ => rfl⟩
  have hrec : ∀ l k, T l k = T (l + 1) k - T (l + 1) (k + 1) := fun l k => by
    simp only [hT, dl_succ]
    rw [show -((l + 1 : ℕ) : ℤ) + 1 = -l by push_cast; ring]; ring
  have ep : ∀ l, EP (T l) := by
    intro l
    have : T l = fun k => ∑ i ∈ range (l + s + 1), (-1) ^ i * h (-l + i) * (k.choose i : κ) := by
      funext k
      rw [hT, dl_eq_sum]
      have e1 : ∀ m, k + 1 ≤ m → ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : κ) * h (-l + (i : ℤ))
          = ∑ i ∈ range m, (-1) ^ i * h (-l + i) * (k.choose i : κ) := fun m hm => by
        rw [← sum_subset (range_mono hm) fun i _ hi => by
          rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp]
        exact sum_congr rfl fun i _ => by ring
      have e2 : ∀ m, l + s + 1 ≤ m → ∑ i ∈ range (l + s + 1), (-1) ^ i * h (-l + i) * (k.choose i : κ)
          = ∑ i ∈ range m, (-1) ^ i * h (-l + i) * (k.choose i : κ) := fun m hm =>
        sum_subset (range_mono hm) fun i _ hi => by
          rw [hpos _ (by simp only [mem_range, not_lt] at hi; omega)]; simp
      rw [e1 (k + 1 + (l + s + 1)) (by omega), e2 (k + 1 + (l + s + 1)) (by omega)]
    rw [this]
    exact EP.sum _ fun i _ => (EP.const _).mul (EP.choose i)
  have nz : ∀ l, ∃ k, T l k ≠ 0 := fun l => ⟨l, by
    rw [hT]
    have := dl_pad (y := h) (n := -(l : ℤ)) (l := l) 0 fun i hi => hneg _ (by omega)
    rw [zero_add] at this
    rw [this]
    simp [h0]⟩
  -- the basic relation
  have E : ∀ l k, L ≤ l → q ≤ l → 1 ≤ k → M + l ≤ k →
      x (-l) * T (l - q) k + β k * T l (k + q) = T l k * x (-l + (q + k : ℕ)) := by
    intro l k h1 h2 h3 h4
    have := hx (-l) k (by omega) h3 (by omega)
    rw [hT, hT, hT, show -((l - q : ℕ) : ℤ) = -l + q by omega, add_comm k q]
    linear_combination this
  let a : ℕ → ℕ → κ := fun l k => T (l + 1) (k + 1) * T l (k + q)
  let d : ℕ → ℕ → κ := fun l k => T l k * T (l + 1) (k + 1 + q)
  let c : ℕ → ℕ → κ := fun l k => T (l + 1) (k + 1) * (x (-l) * T (l - q) k)
    - T l k * (x (-(l + 1 : ℕ)) * T (l + 1 - q) (k + 1))
  have epa : ∀ l, EP (a l) := fun l => ((ep _).shift 1).mul ((ep _).shift q)
  have epd : ∀ l, EP (d l) := fun l => (ep _).mul (((ep (l + 1)).shift q).shift 1)
  have epc : ∀ l, EP (c l) := fun l => (((ep _).shift 1).mul ((EP.const _).mul (ep _))).sub
    ((ep _).mul ((EP.const _).mul ((ep _).shift 1)))
  have F : ∀ l k, L ≤ l → q ≤ l → 1 ≤ k → M + l ≤ k → a l k * β k + c l k = d l k * β (k + 1) := by
    intro l k h1 h2 h3 h4
    have e1 := E l k h1 h2 h3 h4
    have e2 := E (l + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show -((l + 1 : ℕ) : ℤ) + (q + (k + 1) : ℕ) = -l + (q + k : ℕ) by push_cast; ring] at e2
    simp only [a, c, d]
    linear_combination T (l + 1) (k + 1) * e1 - T l k * e2
  by_cases hcase : ∃ l, L + q ≤ l ∧ ∃ k, a l k * d (l + 1) k - a (l + 1) k * d l k ≠ 0
  · obtain ⟨l, hl, hk⟩ := hcase
    obtain ⟨Q, hQ⟩ := ((epa l).mul (epd (l + 1))).sub ((epa (l + 1)).mul (epd l))
    obtain ⟨P, hP⟩ := ((epc (l + 1)).mul (epd l)).sub ((epc l).mul (epd (l + 1)))
    refine ⟨P, Q, ?_, eventually_atTop.mpr ⟨M + l + 2, fun k hk => ?_⟩⟩
    · rintro rfl; obtain ⟨k, hk⟩ := hk; exact hk ((hQ k).trans (by simp))
    · rw [← hQ, ← hP]
      have f1 := F l k (by omega) (by omega) (by omega) (by omega)
      have f2 := F (l + 1) k (by omega) (by omega) (by omega) (by omega)
      linear_combination d (l + 1) k * f1 - d l k * f2
  push Not at hcase
  have lin : ∀ l, L + q + 1 ≤ l → ∃ d σ : κ, d ≠ 0 ∧ ∀ n : ℕ, d * T (l + 1) n = -((n + σ) * T l n) := by
    intro l hl
    obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨γ, hγ⟩ := periodic_ratio hq (P := fun k => T l k * T (l + 2) (k + 1))
      (S := fun k => T (l + 1) k * T (l + 1) (k + 1)) ((ep _).mul ((ep _).shift 1))
      ((ep _).mul ((ep _).shift 1))
      (((ep (l + 1)).ne (nz _)).and (((ep (l + 1)).shift 1).ne (by
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((ep (l + 1)).ne (nz _))
        exact ⟨N, hN _ (by omega)⟩)) |>.exists.imp fun n h => mul_ne_zero h.1 h.2)
      fun k => by
        have := hcase l (by omega) k
        simp only [a, d] at this
        rw [show k + q + 1 = k + 1 + q by ring]
        linear_combination this
    refine linear_ratio (ep (l + 1 + 1)) (ep (l + 1)) (nz _) (nz _) (hrec (l + 1)) (γ := γ) fun n => ?_
    rw [← hrec l]; exact hγ n
  -- the progression
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = L + q + 1 := ⟨_, rfl⟩
  obtain ⟨δ, σ, hδ, hσ⟩ := lin l0 (by omega)
  have prog : ∀ i : ℕ, δ + i ≠ 0 ∧
      ∀ n : ℕ, (δ + i) * T (l0 + i + 1) n = -((n + (σ - i)) * T (l0 + i) n) := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using hδ, fun n => by simpa using hσ n⟩
    | succ i ih =>
      obtain ⟨d', σ', hd', h'⟩ := lin (l0 + i + 1) (by omega)
      obtain ⟨e1, e2⟩ := ratio_step (ep _) (nz _) (hrec (l0 + i)) (hrec (l0 + i + 1)) ih.1 ih.2 h'
      subst e1 e2
      refine ⟨by push_cast; rwa [← add_assoc], fun n => ?_⟩
      have := h' n
      rw [← add_assoc l0 i 1]
      push_cast; linear_combination this
  obtain ⟨e, he⟩ : ∃ e, e = σ + δ := ⟨_, rfl⟩
  have rfs : ∀ (z : κ) (m : ℕ), rf z (m + 1) = rf z m * (z + m) := fun z m => prod_range_succ _ _
  -- shifting the argument
  have sh : ∀ i m k : ℕ, T (l0 + i + 1) (k + m) * rf ((k : κ) + σ - i) m =
      rf ((k : κ) + e) m * T (l0 + i + 1) k := by
    intro i m k
    induction m with
    | zero => simp [rf]
    | succ m ih =>
      have p := (prog i).2 (k + m)
      have r := hrec (l0 + i) (k + m)
      rw [r] at p
      rw [rfs, rfs, ← add_assoc]
      push_cast at p
      rw [he] at ih ⊢
      linear_combination (k + (σ + δ) + m) * ih - rf ((k : κ) + σ - i) m * p
  -- lowering the index
  have lo : ∀ i m k : ℕ, T (l0 + i + m) k * ∏ j ∈ range m, (-(δ + (i + j : ℕ))) =
      T (l0 + i) k * ∏ j ∈ range m, ((k : κ) + σ - (i + j : ℕ)) := by
    intro i m k
    induction m with
    | zero => simp
    | succ m ih =>
      have p := (prog (i + m)).2 k
      rw [prod_range_succ, prod_range_succ, ← add_assoc]
      rw [← add_assoc] at p
      linear_combination (-∏ j ∈ range m, (-(δ + (i + j : ℕ)))) * p +
        ((k : κ) + σ - (i + m : ℕ)) * ih
  have flip : ∀ (z : κ), ∏ j ∈ range q, (z - (j : κ)) = rf (z - q + 1) q := by
    intro z
    rw [rf, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub hq]; push_cast; ring
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  set q := p + 1 with hqdef
  obtain ⟨κ1, h1⟩ : ∃ κ1, κ1 = ∏ j ∈ range q, (-(δ + (0 + j : ℕ))) := ⟨_, rfl⟩
  obtain ⟨κ2, h2⟩ : ∃ κ2, κ2 = ∏ j ∈ range q, (-(δ + (1 + j : ℕ))) := ⟨_, rfl⟩
  have G : ∀ᶠ k : ℕ in atTop, β (k + 1) * rf (((k + 1 : ℕ) : κ) + e) q - β k * rf ((k : κ) + e) q =
      x (-(l0 + q : ℕ)) * κ1 - x (-(l0 + q + 1 : ℕ)) * κ2 := by
    have n2 := ((ep (l0 + q + 1)).shift 1).ne (by
        obtain ⟨N, hN⟩ := eventually_atTop.mp ((ep (l0 + q + 1)).ne (nz _))
        exact ⟨N, hN _ (by omega)⟩)
    filter_upwards [(ep (l0 + q)).ne (nz _), n2, eventually_ge_atTop (M + l0 + q + 1)] with k n1 n2 hk
    have e1 := E (l0 + q) k (by omega) (by omega) (by omega) (by omega)
    have e2 := E (l0 + q + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)
    rw [show -((l0 + q + 1 : ℕ) : ℤ) + (q + (k + 1) : ℕ) = -(l0 + q : ℕ) + (q + k : ℕ) by
      push_cast; ring] at e2
    rw [show l0 + q - q = l0 by omega] at e1
    rw [show l0 + q + 1 - q = l0 + 1 by omega] at e2
    have a1 := lo 0 q k
    have a2 := lo 1 q (k + 1)
    have b1 := sh p q k
    have b2 := sh q q (k + 1)
    have f1 : ∏ j ∈ range q, ((k : κ) + σ - (0 + j : ℕ)) = rf ((k : κ) + σ - p) q := by
      rw [← show (k : κ) + σ - q + 1 = k + σ - p by rw [hqdef]; push_cast; ring, ← flip]
      exact prod_congr rfl fun j _ => by push_cast; ring
    have f2 : ∏ j ∈ range q, (((k + 1 : ℕ) : κ) + σ - (1 + j : ℕ)) = rf ((k : κ) + σ - p) q := by
      rw [← f1]; exact prod_congr rfl fun j _ => by push_cast; ring
    have f3 : ((k + 1 : ℕ) : κ) + σ - q = k + σ - p := by rw [hqdef]; push_cast; ring
    rw [← h1, f1] at a1
    rw [← h2, f2] at a2
    rw [f3] at b2
    rw [show l0 + p + 1 = l0 + q by omega] at b1
    rw [show l0 + 1 + q = l0 + q + 1 by omega] at a2
    simp only [add_zero] at a1
    set R := rf ((k : κ) + σ - p) q
    set Y := x (-(l0 + q : ℕ) + (q + k : ℕ))
    have r1 : x (-(l0 + q : ℕ)) * κ1 + β k * rf ((k : κ) + e) q = R * Y := by
      refine mul_left_cancel₀ n1 ?_
      linear_combination R * e1 + x (-(l0 + q : ℕ)) * a1 - β k * b1
    have r2 : x (-(l0 + q + 1 : ℕ)) * κ2 + β (k + 1) * rf (((k + 1 : ℕ) : κ) + e) q = R * Y := by
      refine mul_left_cancel₀ n2 ?_
      linear_combination R * e2 + x (-(l0 + q + 1 : ℕ)) * a2 - β (k + 1) * b2
    linear_combination r2 - r1
  obtain ⟨N, hN⟩ := eventually_atTop.mp G
  generalize x (-(l0 + q : ℕ)) * κ1 - x (-(l0 + q + 1 : ℕ)) * κ2 = t at hN
  refine ⟨C (β N * rf ((N : κ) + e) q - t * N) + C t * X, ∏ i ∈ range q, (X + C (e + i)), ?_,
    eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  · exact prod_ne_zero_iff.mpr fun i _ => X_add_C_ne_zero _
  · have : ∀ n : ℕ, (∏ i ∈ range q, (X + C (e + (i : κ)))).eval (n : κ) = rf ((n : κ) + e) q := fun n => by
      rw [eval_prod, rf]; exact prod_congr rfl fun i _ => by simp [add_assoc]
    rw [this]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    induction n, hn using Nat.le_induction with
    | base => ring
    | succ n hn ih => have := hN n hn; push_cast at this ⊢; linear_combination this + ih

end Chain
