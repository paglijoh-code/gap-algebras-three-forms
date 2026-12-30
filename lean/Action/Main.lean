import Action.Module
import Action.Witt
import Chain.Main

/-! # The classification of actions (Theorem 1.1, Corollary 1.2) -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset

variable {K : Type*} [Field K] [CharZero K] {q : ℕ}

/-- The list for the Witt algebra. The paper's `X_n(a, λ)` is `X q (n + a) λ`. -/
def WittForm (q : ℕ) (x : ℕ → K) : Prop :=
  (∃ c, ∀ n, x n = c) ∨
  (∃ a l : K, (∀ n : ℕ, a ≠ -n) ∧ ∀ n : ℕ, x n = X q (n + a) l) ∨
  (∀ n : ℕ, 1 ≤ n → x n = X q ((n : K) + 1) 1) ∨
  ∀ n : ℕ, 1 ≤ n → x n = X q ((n : K) + 2) 2

/-- The coefficient of the first entry vanishes at `(1,1)` and `(2,2)`. -/
lemma CC_special (hq : 2 ≤ q) {t : K} (ht : t = 1 ∨ t = 2) (k : ℕ) (hk : 1 ≤ k) : CC q t t k = 0 := by
  have cz : ∀ m : ℕ, 1 ≤ m → (m : K) ≠ 0 := fun m hm => Nat.cast_ne_zero.mpr (by omega)
  have w := witt_mul (K := K) (by omega : 1 ≤ q) k hk
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ne : ∀ (m : ℕ) (z : K), 1 ≤ m → z = m → ∀ i, rf z i ≠ 0 := fun m z hm e =>
    rf_ne_of fun i => by rw [e]; exact_mod_cast (by omega : m + i ≠ 0)
  have hz : ∀ i : ℕ, t + i ≠ 0 := fun i => by
    rcases ht with rfl | rfl <;> exact_mod_cast (by omega)
  have d := dl_X (q := p + 2) (l := t) hz (j + 1) (p + 2)
  rw [CC]
  rw [X]
  generalize dl (j + 1) (fun i : ℕ => X (p + 2) (t + i) t) (p + 2) = u at *
  generalize wittRow K (p + 2) (j + 1) = b at *
  generalize rf ((p + 2 : ℕ) : K) (p + 2) = D at *
  -- all rising factorials in terms of `A`
  have nA : rf (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1) (p + 2) ≠ 0 :=
    ne (j + p + 2) _ (by omega) (by push_cast; ring) _
  have s1 := rf_add (((p + 2 : ℕ) : K) - 1) (j + 1) (p + 2)
  rw [show ((p + 2 : ℕ) : K) - 1 + ((j + 1 : ℕ) : K) = ((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 by ring]
    at s1
  have n1 : rf (t + ((p + 2 : ℕ) : K)) (p + 2 + (j + 1)) ≠ 0 := by
    rcases ht with rfl | rfl
    · exact ne (p + 3) _ (by omega) (by push_cast; ring) _
    · exact ne (p + 4) _ (by omega) (by push_cast; ring) _
  have n2 : rf (t + ((p + 2 + (j + 1) : ℕ) : K)) (p + 2) ≠ 0 := by
    rcases ht with rfl | rfl
    · exact ne (p + j + 4) _ (by omega) (by push_cast; ring) _
    · exact ne (p + j + 5) _ (by omega) (by push_cast; ring) _
  generalize hP : rf (((p + 2 : ℕ) : K) - 1) (j + 1) = P at *
  have c1 : (p : K) + 1 ≠ 0 := by exact_mod_cast cz (p + 1) (by omega)
  have c2 : (p : K) + 2 ≠ 0 := by exact_mod_cast cz (p + 2) (by omega)
  have c3 : (p : K) + 3 ≠ 0 := by exact_mod_cast cz (p + 3) (by omega)
  have f1 : (j : K) + p + 2 ≠ 0 := by exact_mod_cast cz (j + p + 2) (by omega)
  have f2 : (j : K) + p + 3 ≠ 0 := by exact_mod_cast cz (j + p + 3) (by omega)
  have f3 : (j : K) + p + 4 ≠ 0 := by exact_mod_cast cz (j + p + 4) (by omega)
  have g1 : (j : K) + 2 * p + 4 ≠ 0 := by exact_mod_cast cz (j + 2 * p + 4) (by omega)
  have g2 : (j : K) + 2 * p + 5 ≠ 0 := by exact_mod_cast cz (j + 2 * p + 5) (by omega)
  have g3 : (j : K) + 2 * p + 6 ≠ 0 := by exact_mod_cast cz (j + 2 * p + 6) (by omega)
  have g1' : (j : K) + p * 2 + 4 ≠ 0 := by rwa [mul_comm (p : K)]
  have g2' : (j : K) + p * 2 + 5 ≠ 0 := by rwa [mul_comm (p : K)]
  have g3' : (j : K) + p * 2 + 6 ≠ 0 := by rwa [mul_comm (p : K)]
  -- `rf (q-1) (q+k)` two ways, and `A` moved up
  have s2 := rf_succ' (((p + 2 : ℕ) : K) - 1) (p + 2 + j)
  have s3 := rf_succ' (((p + 2 : ℕ) : K) - 1 + 1) (p + 2 + j)
  generalize hA : rf (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1) (p + 2) = A at *
  have m1 := (rf_succ (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1) (p + 2)).symm.trans (rf_succ' _ _)
  have m2 := (rf_succ (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1) (p + 2)).symm.trans (rf_succ' _ _)
  have m3 := (rf_succ (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1 + 1) (p + 2)).symm.trans
    (rf_succ' _ _)
  have t1 := (rf_succ (((p + 2 : ℕ) : K) - 1) (p + 2 + (j + 1))).symm.trans (rf_succ' _ _)
  have t2 := (rf_succ (((p + 2 : ℕ) : K) - 1 + 1) (p + 2 + (j + 1))).symm.trans (rf_succ' _ _)
  have t3 := (rf_succ (((p + 2 : ℕ) : K) - 1 + 1 + 1) (p + 2 + (j + 1))).symm.trans (rf_succ' _ _)
  rw [show p + 2 + (j + 1) = j + 1 + (p + 2) by ring, s1] at t1
  rw [show p + 2 + (j + 1) = j + 1 + (p + 2) by ring] at t2 t3 n1 d
  rw [hA] at m1
  generalize hB1 : rf (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1) (p + 2) = B1 at *
  generalize hB2 : rf (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1 + 1) (p + 2) = B2 at *
  generalize hB3 : rf (((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1 + 1 + 1) (p + 2) = B3 at *
  generalize hT1 : rf (((p + 2 : ℕ) : K) - 1 + 1) (j + 1 + (p + 2)) = T1 at *
  generalize hT2 : rf (((p + 2 : ℕ) : K) - 1 + 1 + 1) (j + 1 + (p + 2)) = T2 at *
  generalize hT3 : rf (((p + 2 : ℕ) : K) - 1 + 1 + 1 + 1) (j + 1 + (p + 2)) = T3 at *
  have eB1 : B1 = A * (j + 2 * p + 4) / (j + p + 2) := by
    rw [eq_div_iff f1]; push_cast at m1; linear_combination -m1
  have eB2 : B2 = B1 * (j + 2 * p + 5) / (j + p + 3) := by
    rw [eq_div_iff f2]; push_cast at m2; linear_combination -m2
  have eB3 : B3 = B2 * (j + 2 * p + 6) / (j + p + 4) := by
    rw [eq_div_iff f3]; push_cast at m3; linear_combination -m3
  have eT1 : T1 = P * A * (j + 2 * p + 4) / (p + 1) := by
    rw [eq_div_iff c1]; push_cast at t1; linear_combination -t1
  have eT2 : T2 = T1 * (j + 2 * p + 5) / (p + 2) := by
    rw [eq_div_iff c2]; push_cast at t2; linear_combination -t2
  have eT3 : T3 = T2 * (j + 2 * p + 6) / (p + 3) := by
    rw [eq_div_iff c3]; push_cast at t3; linear_combination -t3
  have P0 : P ≠ 0 := hP ▸ ne (p + 1) _ (by omega) (by push_cast; ring) _
  have eb : b = D * (j + 1) / A := by rw [eq_div_iff nA, w]; push_cast; ring
  rcases ht with rfl | rfl
  · rw [show (1 : K) + ((p + 2 : ℕ) : K) = ((p + 2 : ℕ) : K) - 1 + 1 + 1 by ring] at d n1
    rw [show (1 : K) + ((p + 2 + (j + 1) : ℕ) : K) = ((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1 + 1
      by push_cast; ring] at n2 ⊢
    rw [hT2] at d n1
    rw [hB2] at n2 ⊢
    rw [← eq_div_iff n1] at d
    rw [d, eb, eB2, eB1, eT2, eT1]
    push_cast
    field_simp
    ring
  · rw [show (2 : K) + ((p + 2 : ℕ) : K) = ((p + 2 : ℕ) : K) - 1 + 1 + 1 + 1 by ring] at d n1
    rw [show (2 : K) + ((p + 2 + (j + 1) : ℕ) : K)
      = ((j + 1 : ℕ) : K) + ((p + 2 : ℕ) : K) - 1 + 1 + 1 + 1 by push_cast; ring] at n2 ⊢
    rw [hT3] at d n1
    rw [hB3] at n2 ⊢
    rw [← eq_div_iff n1] at d
    rw [d, eb, eB3, eB2, eB1, eT3, eT2, eT1]
    push_cast
    field_simp
    ring

/-- The first entry is free at `(1,1)` and `(2,2)`. -/
lemma rel_free (hq : 2 ≤ q) {t : K} (ht : t = 1 ∨ t = 2) {x : ℕ → K}
    (h : ∀ n : ℕ, 1 ≤ n → x n = X q (t + n) t) : Rel q (wittRow K q) x := by
  have hz : ∀ i : ℕ, t + i ≠ 0 := fun i => by
    rcases ht with rfl | rfl <;> exact_mod_cast (by omega)
  have hu := rel_X (K := K) (by omega : 1 ≤ q) t hz
  intro n k hk
  have r := hu n k hk
  have same : ∀ j m, 1 ≤ m → dl j x m = dl j (fun i : ℕ => X q (t + i) t) m := fun j m hm =>
    dl_congr _ _ fun i _ => h _ (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have c := CC_special hq ht k hk
    have p := fun k => (pert (x := x) (u := fun i : ℕ => X q (t + i) t) (fun n hn => h n (by omega)) k).2.2
    rw [CC] at c
    simp only [zero_add, Nat.cast_id] at r ⊢
    rw [p k, p (q + k), same k q (by omega), h (q + k) (by omega), h 1 le_rfl]
    linear_combination r + (x 0 - X q (t + (0 : ℕ)) t) * c
  · simp only [Nat.cast_id] at r ⊢
    rw [same _ _ hn, same _ _ hn, same _ _ (by omega), h n hn, h _ (by omega)]
    exact r

/-- **Theorem 1.1 (3), Witt.** -/
theorem witt_iff (hq : 2 ≤ q) (x : ℕ → K) : Rel q (wittRow K q) x ↔ WittForm q x := by
  constructor
  · intro hx
    rcases witt_classification hq hx with h | ⟨a, l, g⟩
    · exact Or.inl ⟨_, h⟩
    right
    rcases g.zero with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨a, l, ne_neg_iff.mpr g.ne, fun n => ?_⟩
      rw [add_comm]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using h
      · exact g.eq n hn
    · exact Or.inr (Or.inl fun n hn => by rw [add_comm]; exact g.eq n hn)
    · exact Or.inr (Or.inr fun n hn => by rw [add_comm]; exact g.eq n hn)
  · rintro (⟨c, h⟩ | ⟨a, l, ha, h⟩ | h | h)
    · rw [funext h]; exact rel_const q _ c
    · rw [show x = fun n : ℕ => X q (a + n) l from funext fun n => by rw [h, add_comm]]
      exact rel_X (by omega) l (ne_neg_iff.mp ha)
    · exact rel_free hq (Or.inl rfl) fun n hn => by rw [h n hn, add_comm]
    · exact rel_free hq (Or.inr rfl) fun n hn => by rw [h n hn, add_comm]

/-- **Theorem 1.1, coincidences.** -/
theorem coincidences (hq : 2 ≤ q) {a l a' l' : K} (ha : ∀ n : ℕ, a ≠ -n) (ha' : ∀ n : ℕ, a' ≠ -n) :
    (∀ n : ℕ, X q (n + a) l = X q (n + a') l') ↔
      (a = a' ∧ l = l') ∨ (a' = a + 1 ∧ l = 0 ∧ l' = 1) ∨ (a = a' + 1 ∧ l' = 0 ∧ l = 1) := by
  rw [ne_neg_iff] at ha ha'
  have z : ∀ {a : K}, (∀ n : ℕ, a + n ≠ 0) → ∀ n : ℕ, X q (n + a) 0 = X q (n + (a + 1)) 1 :=
    fun {a} ha n => by
      rw [← add_assoc]
      refine X_zero (by rw [add_comm]; exact ha n) (by omega) ?_
      have := ha (n + q); push_cast at this
      convert this using 1; ring
  constructor
  · intro h
    exact coincidence hq (N := 0) fun n _ => ⟨ha n, ha' n, by
      rw [add_comm a, add_comm a']; exact h n⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) n
    · rfl
    · exact z ha n
    · exact (z ha' n).symm

/-- **Theorem 1.1** for modules of the three Lie algebras. -/
theorem classification (hq : 2 ≤ q) {L : Type*} [LieRing L] [LieAlgebra K L]
    {v : Module.Basis (Option ℕ) K L} (hv : IsGap q v)
    {V : Type*} [AddCommGroup V] [Module K V] (w : Module.Basis ℕ K V) (x : ℕ → K) :
    (HasTable q v (0 : ℕ → K) → (IsAction q v w x ↔ CommutingForm q x)) ∧
    (HasTable q v (shiftRow K) → (IsAction q v w x ↔ ShiftForm x)) ∧
    (HasTable q v (wittRow K q) → (IsAction q v w x ↔ WittForm q x)) :=
  ⟨fun h => (isAction_iff w hv h rfl).trans (commuting_iff hq x),
    fun h => (isAction_iff w hv h (by simp [shiftRow])).trans (shift_iff hq x),
    fun h => (isAction_iff w hv h (by simp [wittRow])).trans (witt_iff hq x)⟩

/-- **Corollary 1.2.** Any row with `b 0 = 0` and a nonconstant solution `x` of (R). -/
theorem all_rows (hq : 2 ≤ q) {b x : ℕ → K} (h0 : b 0 = 0) (h : Rel q b x)
    (hc : ¬ ∃ c, ∀ n, x n = c) :
    ∃ μ : K, μ ≠ 0 ∧
      (((fun k => μ * b k) = 0 ∧ CommutingForm q fun n => μ * x n) ∨
       ((fun k => μ * b k) = shiftRow K ∧ ShiftForm fun n => μ * x n) ∨
       ((fun k => μ * b k) = wittRow K q ∧ WittForm q fun n => μ * x n)) := by
  obtain ⟨μ, hμ, hr⟩ := (isModel hq (isChain_of_rel (by omega) h0 h hc)).exists_row (by omega)
  have hs : Rel q (fun k => μ * b k) (fun n => μ * x n) := fun n k hk => by
    have := h n k hk
    simp only [dl_smul]
    linear_combination μ ^ 2 * this
  refine ⟨μ, hμ, ?_⟩
  rcases hr with e | e | e <;> rw [e] at hs
  · exact Or.inl ⟨e, (commuting_iff hq _).mp hs⟩
  · exact Or.inr (Or.inl ⟨e, (shift_iff hq _).mp hs⟩)
  · exact Or.inr (Or.inr ⟨e, (witt_iff hq _).mp hs⟩)

end Action
