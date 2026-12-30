import Chain.Main
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # S0: graded Lie algebras of gap `q`

A gap-`q` algebra has a basis with one vector in each of the degrees `1, q, q+1, …`, and
`[e_1, e_i] = e_{i+1}`. The basis is indexed by `Option ℕ`: `none` has degree `1` and
`some i` has degree `q + i`. -/

namespace Chain
open Finset

section Defs
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A graded Lie algebra with one basis vector in each degree `1, q, q+1, …` and
`[e_1, e_i] = e_{i+1}`. -/
structure IsGap (q : ℕ) (v : Module.Basis (Option ℕ) K L) : Prop where
  step : ∀ i, ⁅v none, v (some i)⁆ = v (some (i + 1))
  graded : ∀ i j, ∃ a : K, ⁅v (some i), v (some j)⁆ = a • v (some (q + i + j))

/-- The bracket table in the basis `v` is `[e_{q+i}, e_{q+j}] = (Δ^i b_j) e_{2q+i+j}`. -/
def HasTable (q : ℕ) (v : Module.Basis (Option ℕ) K L) (b : ℕ → K) : Prop :=
  ∀ i j, ⁅v (some i), v (some j)⁆ = dl i b j • v (some (q + i + j))

end Defs

/-- The shift row `0, 1, 1, …`. -/
def shiftRow (K : Type*) [Field K] (j : ℕ) : K := if j = 0 then 0 else 1

/-- The Witt row, normalised by `w_1 = 1`. -/
def wittRow (K : Type*) [Field K] (q j : ℕ) : K := rf (q : K) q * j / rf ((j : K) + q - 1) q

/-- The three normalised rows. -/
def IsRow {K : Type*} [Field K] (q : ℕ) (b : ℕ → K) : Prop :=
  b = 0 ∨ b = shiftRow K ∨ b = wittRow K q

section Rows
variable {K : Type*} [Field K] [CharZero K] {q : ℕ}

lemma rf_ne (hq : 1 ≤ q) : rf (q : K) q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
  have : ((q + i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact_mod_cast this

lemma wittRow_one (hq : 1 ≤ q) : wittRow K q 1 = 1 := by
  rw [wittRow, Nat.cast_one, add_sub_cancel_left, mul_one, div_self (rf_ne hq)]

/-- A model row is a multiple of one of the three normalised rows. -/
lemma IsModel.exists_row {b : ℕ → K} (hq : 1 ≤ q) (h : IsModel q b) :
    ∃ s : K, s ≠ 0 ∧ IsRow q fun j => s * b j := by
  obtain ⟨h0, c, h⟩ := h
  by_cases hc : c = 0
  · refine ⟨1, one_ne_zero, Or.inl (funext fun j => ?_)⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [h0]
    · rcases h with h | h | h <;> simp [h j hj, hc]
  rcases h with h | h | h
  · refine ⟨1, one_ne_zero, Or.inl (funext fun j => ?_)⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [h0]
    · simp [h j hj]
  · refine ⟨c⁻¹, inv_ne_zero hc, Or.inr (Or.inl (funext fun j => ?_))⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [h0, shiftRow]
    · simp [h j hj, shiftRow, hc, hj.ne']
  · refine ⟨rf (q : K) q * c⁻¹, mul_ne_zero (rf_ne hq) (inv_ne_zero hc),
      Or.inr (Or.inr (funext fun j => ?_))⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [h0, wittRow]
    · rw [h j hj, wittRow]; field_simp

omit [CharZero K] in
lemma isChain_zero : IsChain q (0 : ℕ → K) := by
  have : ∀ i j, dl i (0 : ℕ → K) j = 0 := fun i j => by simp [dl_eq_sum]
  constructor <;> intros <;> simp [this]

omit [CharZero K] in
lemma dl_shiftRow (i j : ℕ) : dl i (shiftRow K) j =
    if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then -1 else 0 := by
  induction i generalizing j with
  | zero => simp [shiftRow]
  | succ i ih =>
    rw [dl_succ, ih, ih]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

omit [CharZero K] in
lemma isChain_shift (hq : 1 ≤ q) : IsChain q (shiftRow K) := by
  have h : ∀ i j, q + i + j ≠ 0 := fun i j => by omega
  constructor
  · intro i j
    simp only [dl_shiftRow]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  · intro i j l
    simp only [dl_shiftRow, h, ite_false]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hl : l = 0 <;> simp [hi, hj, hl]

omit [CharZero K] in
lemma rf_factorial (m n : ℕ) : rf ((n : K) + 1) m * n.factorial = (n + m).factorial := by
  induction m with
  | zero => simp [rf]
  | succ m ih =>
    have : rf ((n : K) + 1) (m + 1) = rf ((n : K) + 1) m * ((n : K) + 1 + m) := by
      simp only [rf, prod_range_succ]
    rw [this, ← add_assoc, Nat.factorial_succ]
    push_cast
    rw [← ih]; ring

/-- The Witt table in closed form. -/
lemma dl_wittRow (p i j : ℕ) : dl i (wittRow K (p + 2)) j =
    rf ((p + 2 : ℕ) : K) (p + 2) / p.factorial *
      ((p + i).factorial * (p + j).factorial * ((j : K) - i) / (2 * p + 2 + i + j).factorial) := by
  have fn : ∀ n : ℕ, (n.factorial : K) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.factorial_ne_zero
  induction i generalizing j with
  | zero =>
    have h := rf_factorial (K := K) (p + 2) (p + j)
    have e : ((p + j : ℕ) : K) + 1 = (j : K) + ((p + 2 : ℕ) : K) - 1 := by push_cast; ring
    rw [e, show p + j + (p + 2) = 2 * p + 2 + 0 + j by ring] at h
    have r : rf ((j : K) + ((p + 2 : ℕ) : K) - 1) (p + 2) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h; exact fn _ h.symm
    have := fn p; have := fn (p + j)
    rw [dl_zero, wittRow, ← h, Nat.cast_zero, sub_zero, add_zero]
    field_simp
  | succ i ih =>
    rw [dl_succ, ih, ih, ← mul_sub]
    congr 1
    rw [show p + (i + 1) = p + i + 1 by ring, show p + (j + 1) = p + j + 1 by ring,
      show 2 * p + 2 + (i + 1) + j = 2 * p + 2 + i + j + 1 by ring,
      show 2 * p + 2 + i + (j + 1) = 2 * p + 2 + i + j + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h1 := fn (2 * p + 2 + i + j)
    have h2 : (2 * (p : K) + 2 + i + j + 1) ≠ 0 := by
      have : ((2 * p + 2 + i + j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact_mod_cast this
    push_cast
    rw [div_sub_div _ _ h1 (mul_ne_zero h2 h1), div_eq_div_iff
      (mul_ne_zero h1 (mul_ne_zero h2 h1)) (mul_ne_zero h2 h1)]
    ring

lemma isChain_witt (hq : 2 ≤ q) : IsChain q (wittRow K q) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have fn : ∀ n : ℕ, (n.factorial : K) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.factorial_ne_zero
  constructor
  · intro i j
    rw [dl_wittRow, dl_wittRow, show 2 * p + 2 + j + i = 2 * p + 2 + i + j by ring]; ring
  · intro i j l
    simp only [dl_wittRow]
    generalize rf ((p + 2 : ℕ) : K) (p + 2) / (p.factorial : K) = C
    rw [show p + (p + 2 + i + j) = 2 * p + 2 + i + j by ring,
      show p + (p + 2 + j + l) = 2 * p + 2 + j + l by ring,
      show p + (p + 2 + l + i) = 2 * p + 2 + l + i by ring,
      show 2 * p + 2 + (p + 2 + i + j) + l = 3 * p + 4 + i + j + l by ring,
      show 2 * p + 2 + (p + 2 + j + l) + i = 3 * p + 4 + i + j + l by ring,
      show 2 * p + 2 + (p + 2 + l + i) + j = 3 * p + 4 + i + j + l by ring]
    have := fn (2 * p + 2 + i + j); have := fn (2 * p + 2 + j + l)
    have := fn (2 * p + 2 + l + i); have := fn (3 * p + 4 + i + j + l)
    push_cast
    field_simp
    ring

lemma IsRow.isChain (hq : 2 ≤ q) {b : ℕ → K} (h : IsRow q b) : IsChain q b := by
  rcases h with rfl | rfl | rfl
  · exact isChain_zero
  · exact isChain_shift (by omega)
  · exact isChain_witt hq

/-- The shift and Witt rows differ. -/
lemma wittRow_ne_shiftRow (hq : 2 ≤ q) : wittRow K q ≠ shiftRow K := by
  intro h
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  -- in the shift table `e_{q+1}` and `e_{q+2}` commute; in the Witt table they do not
  have h1 := dl_wittRow (K := K) p 1 2
  rw [h, dl_shiftRow] at h1
  have fn : ∀ n : ℕ, (n.factorial : K) ≠ 0 := fun n => Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have r := rf_ne (K := K) (q := p + 2) (by omega)
  have : (((2 : ℕ) : K) - (1 : ℕ)) = 1 := by norm_num
  rw [this] at h1
  simp only [one_ne_zero, OfNat.ofNat_ne_zero, ite_false] at h1
  exact mul_ne_zero (div_ne_zero r (fn _))
    (div_ne_zero (mul_ne_zero (mul_ne_zero (fn _) (fn _)) one_ne_zero) (fn _)) h1.symm

/-- Distinct normalised rows are not proportional. -/
lemma IsRow.eq_of_smul (hq : 2 ≤ q) {b b' : ℕ → K} (h : IsRow q b) (h' : IsRow q b')
    {s : K} (hs : s ≠ 0) (e : ∀ j, b j = s * b' j) : b = b' := by
  have w1 := wittRow_one (K := K) (q := q) (by omega)
  have s1 : shiftRow K 1 = 1 := by simp [shiftRow]
  have e1 := e 1
  have scale : b 1 = 1 → b' 1 = 1 → b = b' := fun h1 h2 => funext fun j => by
    rw [h1, h2, mul_one] at e1; rw [e, ← e1, one_mul]
  rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl
  · rfl
  · rw [s1] at e1; simp [hs.symm] at e1
  · rw [w1] at e1; simp [hs.symm] at e1
  · rw [s1] at e1; simp at e1
  · rfl
  · exact scale s1 w1
  · rw [w1] at e1; simp at e1
  · exact scale w1 s1
  · rfl

end Rows

section Classify
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {q : ℕ}
  {v : Module.Basis (Option ℕ) K L}

/-- The table of a gap algebra is given by the differences of its first row. -/
theorem IsGap.exists_chain (h : IsGap q v) : ∃ b, IsChain q b ∧ HasTable q v b := by
  choose A hA using h.graded
  have inj : ∀ n {x y : K}, x • v (some n) = y • v (some n) → x = y := fun n x y e =>
    smul_left_injective K (v.ne_zero (some n)) e
  have st : ∀ i j, A (i + 1) j = A i j - A i (j + 1) := by
    intro i j
    have e := leibniz_lie (v none) (v (some i)) (v (some j))
    rw [hA, lie_smul, h.step, h.step, h.step, hA, hA, show q + (i + 1) + j = q + i + j + 1 by ring,
      show q + i + (j + 1) = q + i + j + 1 by ring, ← add_smul] at e
    rw [inj _ e]; ring
  have dA : ∀ i j, A i j = dl i (A 0) j := by
    intro i
    induction i with
    | zero => intro j; rfl
    | succ i ih => intro j; rw [st, dl_succ, ih, ih]
  refine ⟨A 0, ⟨fun i j => ?_, fun i j l => ?_⟩, fun i j => by rw [hA, dA]⟩
  · rw [← dA, ← dA]
    have e := lie_skew (v (some i)) (v (some j))
    rw [hA, hA, show q + j + i = q + i + j by ring, ← neg_smul] at e
    exact (inj _ e).symm
  · simp only [← dA]
    have e := lie_jacobi (v (some i)) (v (some j)) (v (some l))
    have t : ∀ a b c, ⁅v (some a), ⁅v (some b), v (some c)⁆⁆ =
        -((A b c * A (q + b + c) a) • v (some (q + (q + b + c) + a))) := by
      intro a b c
      rw [hA, lie_smul, ← lie_skew, hA, smul_neg, smul_smul]
    rw [t, t, t, show q + (q + j + l) + i = q + (q + i + j) + l by ring,
      show q + (q + l + i) + j = q + (q + i + j) + l by ring, ← neg_add, ← neg_add, ← add_smul,
      ← add_smul, neg_eq_zero] at e
    have := (smul_eq_zero.mp e).resolve_right (v.ne_zero _)
    linear_combination this

/-- **Classification of gap algebras.** After rescaling the vectors of degree at least `q` by one
constant, the table is the commuting, the shift or the Witt table. -/
theorem IsGap.classification [CharZero K] (hq : 2 ≤ q) (h : IsGap q v) :
    ∃ (w : Module.Basis (Option ℕ) K L) (s : K) (b : ℕ → K), s ≠ 0 ∧ w none = v none ∧
      (∀ i, w (some i) = s • v (some i)) ∧ IsGap q w ∧ IsRow q b ∧ HasTable q w b := by
  obtain ⟨b, hb, ht⟩ := h.exists_chain
  obtain ⟨s, hs, hr⟩ := (isModel hq hb).exists_row (by omega)
  let u : Option ℕ → Kˣ := fun o => o.elim 1 fun _ => Units.mk0 s hs
  have w0 : v.unitsSMul u none = v none := by simp [u, Module.Basis.unitsSMul_apply]
  have w1 : ∀ i, v.unitsSMul u (some i) = s • v (some i) := fun i => by
    simp [u, Module.Basis.unitsSMul_apply, Units.smul_def]
  have tab : HasTable q (v.unitsSMul u) fun j => s * b j := fun i j => by
    rw [w1, w1, w1, smul_lie, lie_smul, ht, dl_smul, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  exact ⟨v.unitsSMul u, s, _, hs, w0, w1, ⟨fun i => by rw [w0, w1, w1, lie_smul, h.step],
    fun i j => ⟨_, tab i j⟩⟩, hr, tab⟩

/-- The three tables are pairwise inequivalent under degree-preserving isomorphisms. -/
theorem table_unique [CharZero K] {L' : Type*} [LieRing L'] [LieAlgebra K L']
    {v' : Module.Basis (Option ℕ) K L'} (hq : 2 ≤ q) (h : IsGap q v) (h' : IsGap q v')
    {b b' : ℕ → K} (hb : IsRow q b) (hb' : IsRow q b') (ht : HasTable q v b)
    (ht' : HasTable q v' b') (φ : L ≃ₗ⁅K⁆ L') (hφ : ∀ o, ∃ a : K, φ (v o) = a • v' o) : b = b' := by
  choose a ha using hφ
  have a0 : ∀ o, a o ≠ 0 := fun o h0 => v.ne_zero o (φ.injective
    (show φ (v o) = φ 0 by rw [ha, h0, zero_smul]; exact (map_zero φ.toLinearEquiv).symm))
  have st : ∀ i, a (some (i + 1)) = a none * a (some i) := fun i => by
    have e := congrArg φ (h.step i)
    rw [LieEquiv.map_lie, ha, ha, ha, smul_lie, lie_smul, h'.step, smul_smul] at e
    exact (smul_left_injective K (v'.ne_zero _) e).symm
  have pw : ∀ i, a (some i) = a none ^ i * a (some 0) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [st, ih]; ring
  refine hb.eq_of_smul hq hb' (s := a (some 0) / a none ^ q) (div_ne_zero (a0 _) (pow_ne_zero _ (a0 _)))
    fun j => ?_
  have e := congrArg φ (ht 0 j)
  rw [LieEquiv.map_lie, ha, ha, smul_lie, lie_smul, ht', map_smul, ha, smul_smul, smul_smul,
    smul_smul] at e
  have e := smul_left_injective K (v'.ne_zero _) e
  simp only [dl_zero, add_zero] at e
  rw [pw j, pw (q + j), pow_add] at e
  have h1 := a0 none; have h2 := a0 (some 0)
  have h3 := pow_ne_zero j h1; have h4 := pow_ne_zero q h1
  rw [div_mul_eq_mul_div, eq_div_iff h4]
  refine mul_left_cancel₀ (mul_ne_zero h3 h2) ?_
  linear_combination -e

end Classify

/-! ## Every chain comes from an algebra -/

section Build
universe u
variable {K : Type*} [Field K]

/-- The underlying space of the algebra with table `b`. -/
def Alg (_q : ℕ) (_b : ℕ → K) : Type _ := Option ℕ →₀ K

variable {q : ℕ} {b : ℕ → K}

noncomputable instance : AddCommGroup (Alg q b) := inferInstanceAs (AddCommGroup (Option ℕ →₀ K))
noncomputable instance : Module K (Alg q b) := inferInstanceAs (Module K (Option ℕ →₀ K))

/-- The basis of `Alg q b`. -/
noncomputable def Alg.basis (q : ℕ) (b : ℕ → K) : Module.Basis (Option ℕ) K (Alg q b) :=
  Module.Basis.ofRepr (LinearEquiv.refl K (Option ℕ →₀ K))

/-- The bracket on basis vectors. -/
noncomputable def Alg.tab (q : ℕ) (b : ℕ → K) : Option ℕ → Option ℕ → Alg q b
  | none, none => 0
  | none, some i => Alg.basis q b (some (i + 1))
  | some i, none => -Alg.basis q b (some (i + 1))
  | some i, some j => dl i b j • Alg.basis q b (some (q + i + j))

/-- The bilinear bracket. -/
noncomputable def Alg.br (q : ℕ) (b : ℕ → K) : Alg q b →ₗ[K] Alg q b →ₗ[K] Alg q b :=
  (Alg.basis q b).constr K fun o => (Alg.basis q b).constr K (Alg.tab q b o)

lemma Alg.br_basis (o o' : Option ℕ) :
    Alg.br q b (Alg.basis q b o) (Alg.basis q b o') = Alg.tab q b o o' := by
  rw [Alg.br, Module.Basis.constr_basis, Module.Basis.constr_basis]

lemma Alg.br_skew (hb : IsChain q b) (x y : Alg q b) : Alg.br q b x y = -Alg.br q b y x := by
  have : Alg.br q b = -(Alg.br q b).flip := by
    refine (Alg.basis q b).ext fun o => (Alg.basis q b).ext fun o' => ?_
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.flip_apply, br_basis, br_basis]
    rcases o with _ | i <;> rcases o' with _ | j
    · simp [tab]
    · simp [tab]
    · simp [tab]
    · simp only [tab]
      rw [hb.skew, show q + j + i = q + i + j by ring, neg_smul]
  exact congrArg (fun f => f x y) this

lemma Alg.ind {P : Alg q b → Prop} (h : ∀ o, P (Alg.basis q b o)) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (a : K) x, P x → P (a • x)) (x : Alg q b) : P x :=
  Submodule.span_induction (p := fun x _ => P x) (by rintro _ ⟨o, rfl⟩; exact h o) h0
    (fun x y _ _ => ha x y) (fun a x _ => hs a x) ((Alg.basis q b).mem_span x)

lemma Alg.br_leibniz (hb : IsChain q b) (x y z : Alg q b) :
    Alg.br q b x (Alg.br q b y z) = Alg.br q b (Alg.br q b x y) z + Alg.br q b y (Alg.br q b x z) := by
  induction x using Alg.ind with
  | h0 => simp
  | ha x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  | hs a x h => simp only [map_smul, LinearMap.smul_apply, h, smul_add]
  | h o1 =>
  induction y using Alg.ind with
  | h0 => simp
  | ha x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  | hs a x h => simp only [map_smul, LinearMap.smul_apply, h, smul_add]
  | h o2 =>
  induction z using Alg.ind with
  | h0 => simp
  | ha x x' h h' => simp only [map_add, h, h']; abel
  | hs a x h => simp only [map_smul, h, smul_add]
  | h o3 =>
  have e1 : ∀ i j, dl (i + 1) b j = dl i b j - dl i b (j + 1) := fun i j => dl_succ i b j
  rcases o1 with _ | i <;> rcases o2 with _ | j <;> rcases o3 with _ | l <;>
    simp only [br_basis, tab, map_zero, map_neg, map_smul, LinearMap.zero_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, zero_add, add_zero]
  · rw [show q + (j + 1) + l = q + j + l + 1 by ring, show q + j + (l + 1) = q + j + l + 1 by ring,
      ← add_smul, e1, sub_add_cancel]
  · abel
  · rw [show q + (i + 1) + l = q + i + l + 1 by ring, show q + i + (l + 1) = q + i + l + 1 by ring,
      e1]
    module
  · rw [show q + i + (j + 1) = q + i + j + 1 by ring,
      show q + j + (i + 1) = q + i + j + 1 by ring, hb.skew j (i + 1), e1]
    module
  · rw [show q + i + (q + j + l) = q + (q + i + j) + l by ring,
      show q + j + (q + i + l) = q + (q + i + j) + l by ring, smul_smul, smul_smul, smul_smul,
      ← add_smul]
    congr 1
    have := hb.jac i j l
    rw [hb.skew (q + j + l) i, hb.skew l i, hb.skew (q + l + i) j, show q + l + i = q + i + l by ring] at this
    linear_combination -this

/-- The Lie ring attached to a chain. -/
@[reducible] noncomputable def Alg.lieRing [CharZero K] (hb : IsChain q b) : LieRing (Alg q b) where
  bracket x y := Alg.br q b x y
  add_lie x y z := LinearMap.congr_fun ((Alg.br q b).map_add x y) z
  lie_add x y z := (Alg.br q b x).map_add y z
  lie_self x := by
    change Alg.br q b x x = 0
    have h := Alg.br_skew hb x x
    have h2 : (2 : K) • Alg.br q b x x = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  leibniz_lie x y z := Alg.br_leibniz hb x y z

/-- **Existence.** Every chain is the table of a gap algebra. In particular each of the three
normalised rows occurs. -/
theorem IsChain.exists_algebra {K : Type u} [Field K] [CharZero K] {b : ℕ → K}
    (hb : IsChain q b) :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra K L) (v : Module.Basis (Option ℕ) K L),
      IsGap q v ∧ HasTable q v b := by
  let := Alg.lieRing hb
  let : LieAlgebra K (Alg q b) :=
    { (inferInstance : Module K (Alg q b)) with
      lie_smul := fun a x y => (Alg.br q b x).map_smul a y }
  have t : HasTable q (Alg.basis q b) b := fun i j => Alg.br_basis (some i) (some j)
  exact ⟨Alg q b, inferInstance, inferInstance, Alg.basis q b,
    ⟨fun i => Alg.br_basis none (some i), fun i j => ⟨_, t i j⟩⟩, t⟩

end Build
end Chain
