import Action.Rows
import Chain.Algebra
import Mathlib.Tactic.NoncommRing
import Mathlib.Basic.Denumerable

/-! # Actions as graded modules

`IsAction q v w x` says that the algebra with basis `v` acts on the space with basis `w` by `e_1 v_n = v_{n+1}` and
`e_q v_n = x_n v_{n+q}`. Lemma 2.1 identifies this with the equations `Rel q b x`. -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset

section Table
variable {K : Type*} [CommRing K] {q : ℕ} {b x : ℕ → K}

/-- The equations (R) give all brackets of the operators `X_i v_n = (Δ^i x)_n v_{n+q+i}`. -/
theorem table_of_rel (h0 : b 0 = 0) (h : Rel q b x) (i j n : ℕ) :
    dl i x (n + (q + j)) * dl j x n - dl j x (n + (q + i)) * dl i x n
      = dl i b j * dl (q + i + j) x n := by
  induction i generalizing j n with
  | zero =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [h0]
    · have := h n j hj
      simp only [Nat.cast_id] at this
      simp only [dl_zero, add_zero]
      linear_combination -this
  | succ i ih =>
    have a := ih j n
    have b1 := ih j (n + 1)
    have c := ih (j + 1) n
    have e1 := dl_succ i x n
    have e2 := dl_succ i x (n + (q + j))
    have e3 := dl_succ i b j
    have e4 := dl_succ (q + i + j) x n
    have e5 := dl_succ j x n
    have e6 := dl_succ j x (n + (q + i))
    rw [show n + 1 + (q + j) = n + (q + j) + 1 by ring,
      show n + 1 + (q + i) = n + (q + i) + 1 by ring] at b1
    rw [show n + (q + (j + 1)) = n + (q + j) + 1 by ring, ← add_assoc (q + i) j 1, e4, e5, e6] at c
    rw [show n + (q + (i + 1)) = n + (q + i) + 1 by ring,
      show q + (i + 1) + j = q + i + j + 1 by ring, e1, e2, e3, e4]
    linear_combination a - b1 - c

end Table

variable {K : Type*} [Field K] {q : ℕ} {b x : ℕ → K}
variable {V : Type*} [AddCommGroup V] [Module K V] (w : Module.Basis ℕ K V)

/-- The operator `v_n ↦ (Δ^i x)_n v_{n+q+i}`. -/
noncomputable def op (q : ℕ) (x : ℕ → K) (i : ℕ) : Module.End K V :=
  w.constr K fun n => dl i x n • w (n + (q + i))

/-- The unit shift. -/
noncomputable def shiftOp : Module.End K V := w.constr K fun n => w (n + 1)

@[simp] lemma op_basis (i n : ℕ) : op w q x i (w n) = dl i x n • w (n + (q + i)) := by simp [op]

@[simp] lemma shiftOp_basis (n : ℕ) : shiftOp w (w n) = w (n + 1) := by simp [shiftOp]

lemma shift_op (i : ℕ) : shiftOp w * op w q x i - op w q x i * shiftOp w = op w q x (i + 1) := by
  refine w.ext fun n => ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [op_basis, shiftOp_basis, map_smul]
  rw [show n + 1 + (q + i) = n + (q + i) + 1 by ring, show n + (q + (i + 1)) = n + (q + i) + 1 by ring,
    ← sub_smul, dl_succ]

/-- All brackets of the operators. -/
lemma op_op (h0 : b 0 = 0) (h : Rel q b x) (i j : ℕ) :
    op w q x i * op w q x j - op w q x j * op w q x i = dl i b j • op w q x (q + i + j) := by
  refine w.ext fun n => ?_
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply]
  simp only [op_basis, map_smul, smul_smul]
  rw [show n + (q + i) + (q + j) = n + (q + j) + (q + i) by ring,
    show n + (q + (q + i + j)) = n + (q + j) + (q + i) by ring, ← sub_smul]
  congr 1
  linear_combination table_of_rel h0 h i j n

section Lie
variable {L : Type*} [LieRing L] [LieAlgebra K L]

/-- `x` is an action: `e_1 v_n = v_{n+1}`, `e_q v_n = x_n v_{n+q}` defines a module of the Lie
algebra with basis `v` (`v none = e_1`, `v (some i) = e_{q+i}`) on the space with basis `w`
(`w n = v_n`). A module is a linear map to operators that takes brackets to commutators. -/
def IsAction (q : ℕ) (v : Module.Basis (Option ℕ) K L) (w : Module.Basis ℕ K V) (x : ℕ → K) : Prop :=
  ∃ φ : L →ₗ[K] Module.End K V, (∀ y z, φ ⁅y, z⁆ = φ y * φ z - φ z * φ y) ∧
    (∀ n, φ (v none) (w n) = w (n + 1)) ∧ ∀ n, φ (v (some 0)) (w n) = x n • w (n + q)

variable {v : Module.Basis (Option ℕ) K L}

/-- **Lemma 2.1.** The actions are the solutions of (R). -/
theorem isAction_iff (hv : IsGap q v) (ht : HasTable q v b) (h0 : b 0 = 0) :
    IsAction q v w x ↔ Rel q b x := by
  constructor
  · rintro ⟨φ, hφ, h1, hq⟩ n k hk
    have s1 : φ (v none) = shiftOp w := w.ext fun n => by simp [h1]
    have X : ∀ i, φ (v (some i)) = op w q x i := fun i => by
      induction i with
      | zero => exact w.ext fun n => by simp [hq]
      | succ i ih => rw [← hv.step, hφ, s1, ih, shift_op]
    have e := congrArg φ (ht 0 k)
    rw [hφ, map_smul, X, X, X] at e
    have e := LinearMap.congr_fun e (w n)
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply] at e
    simp only [op_basis, map_smul, smul_smul] at e
    rw [show n + (q + 0) + (q + k) = n + (q + k) + (q + 0) by ring,
      show n + (q + (q + 0 + k)) = n + (q + k) + (q + 0) by ring, ← sub_smul] at e
    have e := smul_left_injective K (w.ne_zero _) e
    simp only [dl_zero, add_zero] at e
    simp only [Nat.cast_id]
    linear_combination -e
  · intro h
    let f : L →ₗ[K] Module.End K V := v.constr K fun o => o.elim (shiftOp w) (op w q x)
    have f0 : f (v none) = shiftOp w := by simp [f]
    have fi : ∀ i, f (v (some i)) = op w q x i := fun i => by simp [f]
    have key : ∀ o o', f ⁅v o, v o'⁆ = f (v o) * f (v o') - f (v o') * f (v o) := by
      rintro (_ | i) (_ | j)
      · rw [lie_self, map_zero, sub_self]
      · rw [hv.step, fi, fi, f0, shift_op]
      · rw [← lie_skew, map_neg, hv.step, fi, fi, f0, ← shift_op, neg_sub]
      · rw [ht, map_smul, fi, fi, fi, op_op w h0 h]
    have all : ∀ y z, f ⁅y, z⁆ = f y * f z - f z * f y := by
      let μ := LinearMap.mul K (Module.End K V)
      have : (LieModule.toEnd K L L : L →ₗ[K] Module.End K L).compr₂ f =
          (μ.comp f).compl₂ f - ((μ.comp f).compl₂ f).flip :=
        v.ext fun o => v.ext fun o' => by simpa [μ] using key o o'
      exact fun y z => by simpa [μ] using LinearMap.congr_fun (LinearMap.congr_fun this y) z
    exact ⟨f, all, fun n => by simp [f0], fun n => by simp [fi]⟩

end Lie

/-- For a nonconstant action no difference vanishes identically. -/
lemma dl_ne [CharZero K] (hq : 1 ≤ q) (h0 : b 0 = 0) (h : Rel q b x) (hc : ¬ ∃ c, ∀ n, x n = c) (m : ℕ) :
    ∃ n, dl m x n ≠ 0 := by
  classical
  by_contra hm
  push Not at hm
  have ex : ∃ m, ∀ n, dl m x n = 0 := ⟨m, hm⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, (∀ n, dl m x n = 0) ∧ ∀ i < m, ¬ ∀ n, dl i x n = 0 :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have const : ∀ f : ℕ → K, (∀ n, f n - f (n + 1) = 0) → ∀ n, f n = f 0 := fun f hf n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih]; exact (sub_eq_zero.mp (hf n)).symm
  obtain ⟨m, rfl⟩ : ∃ i, m = i + 2 := by
    rcases m with _ | _ | m
    · exact absurd ⟨0, hm⟩ hc
    · exact absurd ⟨x 0, const x fun n => by rw [← dl_one]; exact hm n⟩ hc
    · exact ⟨m, rfl⟩
  have c1 := const (dl (m + 1) x) fun n => by rw [← dl_succ]; exact hm n
  have c0 : dl (m + 1) x 0 ≠ 0 := fun h => hmin (m + 1) (by omega) fun n => (c1 n).trans h
  have van : dl (q + (m + 1) + m) x 0 = 0 := by
    rw [show q + (m + 1) + m = (q + m - 1) + (m + 2) by omega, dl_add,
      dl_congr (g := fun _ => 0) _ 0 fun i _ => hm _]
    simp [dl_eq_sum]
  have t := table_of_rel h0 h (m + 1) m 0
  rw [van, mul_zero, c1] at t
  have lin : ∀ n, dl m x n = dl m x 0 - n * dl (m + 1) x 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := dl_succ m x n
      rw [c1] at this
      push_cast; linear_combination ih + this
  rw [lin (0 + (q + (m + 1)))] at t
  have : dl (m + 1) x 0 ^ 2 * ((q + (m + 1) : ℕ) : K) = 0 := by
    rw [zero_add] at t; linear_combination t
  exact mul_ne_zero (pow_ne_zero 2 c0) (Nat.cast_ne_zero.mpr (by omega)) this

/-- A row with a nonconstant action satisfies antisymmetry and the Jacobi identity. -/
theorem isChain_of_rel [CharZero K] (hq : 1 ≤ q) (h0 : b 0 = 0) (h : Rel q b x)
    (hc : ¬ ∃ c, ∀ n, x n = c) : IsChain q b := by
  let w := (Alg.basis q b).reindex (Denumerable.eqv (Option ℕ))
  have ne : ∀ m, op w q x m ≠ 0 := fun m hm => by
    obtain ⟨n, hn⟩ := dl_ne hq h0 h hc m
    have := LinearMap.congr_fun hm (w n)
    rw [op_basis, LinearMap.zero_apply] at this
    exact hn ((smul_eq_zero.mp this).resolve_right (w.ne_zero _))
  have sm : ∀ m (c : K), c • op w q x m = 0 → c = 0 := fun m c hh =>
    (smul_eq_zero.mp hh).resolve_right (ne m)
  constructor
  · intro i j
    have a := op_op w h0 h i j
    have a' := op_op w h0 h j i
    rw [show q + j + i = q + i + j by ring] at a'
    have := sm (q + i + j) (dl i b j + dl j b i) (by rw [add_smul, ← a, ← a']; abel)
    linear_combination this
  · intro i j l
    -- `[[X_i, X_j], X_l]` and its rotations
    have T : ∀ i j l, dl i b j • dl (q + i + j) b l • op w q x (q + (q + i + j) + l) =
        (op w q x i * op w q x j - op w q x j * op w q x i) * op w q x l
          - op w q x l * (op w q x i * op w q x j - op w q x j * op w q x i) := fun i j l => by
      rw [← op_op w h0 h (q + i + j) l, op_op w h0 h i j, smul_sub, smul_mul_assoc, mul_smul_comm]
    have a := T i j l
    have b1 := T j l i
    have c := T l i j
    rw [show q + (q + j + l) + i = q + (q + i + j) + l by ring] at b1
    rw [show q + (q + l + i) + j = q + (q + i + j) + l by ring] at c
    refine sm (q + (q + i + j) + l) _ ?_
    rw [add_smul, add_smul, mul_smul, mul_smul, mul_smul, a, b1, c]
    noncomm_ring

end Action
