import Threshold.Frame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Lemma 2.4: the derivative of the frame map at the mark, computed by the product rule, is
bijective. Both halves go entry by entry: rows `t i` or `π i j` first, then the slice. -/

open MvPolynomial

namespace Threshold

/-! ### The product rule -/

section
variable {σ : Type} [Fintype σ] (x v : σ → ℚ)

/-- The derivative of one polynomial at `x` in the direction `v`. -/
noncomputable def dir (p : MvPolynomial σ ℚ) : ℚ := ∑ j, eval x (pderiv j p) * v j

theorem dir_zero : dir x v 0 = 0 := by simp [dir]

theorem dir_one : dir x v 1 = 0 := by simp [dir]

theorem dir_X (i : σ) : dir x v (X i) = v i := by
  classical
  simp [dir, pderiv_X, Pi.single_apply, apply_ite (eval x), ite_mul]

theorem dir_add (p q : MvPolynomial σ ℚ) : dir x v (p + q) = dir x v p + dir x v q := by
  simp [dir, add_mul, Finset.sum_add_distrib]

theorem dir_mul (p q : MvPolynomial σ ℚ) :
    dir x v (p * q) = dir x v p * eval x q + eval x p * dir x v q := by
  simp only [dir, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_mul, map_add, map_mul, map_mul]
  ring

theorem dir_sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℚ) :
    dir x v (∑ k ∈ s, f k) = ∑ k ∈ s, dir x v (f k) := by
  simp only [dir, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem dir_matrix_mul {ι : Type} [Fintype ι] (M N : Matrix ι ι (MvPolynomial σ ℚ)) :
    (M * N).map (dir x v) =
      M.map (dir x v) * N.map (eval x) + M.map (eval x) * N.map (dir x v) := by
  ext a c
  simp [Matrix.mul_apply, dir_sum, dir_mul, Finset.sum_add_distrib]

end

/-! ### The formula -/

variable {n r : ℕ} {t : Fin n → Fin r} {π : Fin n → Fin n → Fin r × Fin r}

/-- The velocity of the points. -/
def dotP (v : Par t π → ℚ) (i : Fin n) (ν : Fin r) : ℚ :=
  if h : ν ≠ t i then v (.inr (.inl ⟨(i, ν), h⟩)) else 0

/-- The velocity of the frame of `W`. -/
def dotK (v : Par t π → ℚ) (a c : Ix n) : ℚ :=
  if h : a.1 ≠ c.1 then v (.inr (.inr (.inr (.inl ⟨(a, c), h⟩)))) else 0

variable {P : Fin n → Fin r → ℚ}
  {b : ∀ i : Fin n, Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) →
    Fin (9 * (i.val + 1)) → ℚ} {L : Fin n → Fin n → Fin n → ℚ}

theorem deriv_inl (v : Par t π → ℚ) (q : Ix n × Ix n × Ix n) :
    deriv (frame t π) (mark P t π b L) v (.inl q) = v (.inl q) :=
  dir_X _ _ _

theorem deriv_inr (hP : ∀ i, P i (t i) = 1) (v : Par t π → ℚ) (a c : Ix n) (ν : Fin r) :
    deriv (frame t π) (mark P t π b L) v (.inr (a, c, ν)) =
      parG t π v a c * P c.1 ν + (if a = c then dotP v a.1 ν else 0) + parZ t π v ν a c +
        P a.1 ν * dotK v a c := by
  set x := mark P t π b L with hx
  have gv : (parG t π X).map (eval x) = 1 := by
    ext a c
    simp [parG, hx, mark, Matrix.one_apply]
  have kv : (parK t π X).map (eval x) = 1 := by
    ext a c
    by_cases h : a.1 = c.1
    · by_cases h' : a = c <;> simp [parK, h, h', Matrix.one_apply]
    · have h' : a ≠ c := fun e ↦ h (e ▸ rfl)
      simp [parK, h, h', hx, mark]
  have pv : ∀ i, eval x (parP t π X i ν) = P i ν := by
    intro i
    by_cases h : ν = t i
    · simp [parP, h, hP]
    · simp [parP, h, hx, mark]
  have sv : (sliceC t π X ν).map (eval x) = Matrix.diagonal fun a ↦ P a.1 ν := by
    ext a c
    have z : eval x (parZ t π X ν a c) = 0 := by
      by_cases h : Slice t π (a, c, ν) <;> simp [parZ, h, hx, mark]
    by_cases h : a = c <;> simp [sliceC, h, z, pv]; simpa [h] using z
  have gd : (parG t π X).map (dir x v) = parG t π v := by
    ext a c
    simp [parG, dir_X]
  have kd : (parK t π X).map (dir x v) = Matrix.of (dotK v) := by
    ext a c
    by_cases h : a.1 = c.1
    · by_cases h' : a = c <;> simp [parK, dotK, h, h', dir_zero, dir_one]
    · simp [parK, dotK, h, dir_X]
  have pd : ∀ i, dir x v (parP t π X i ν) = dotP v i ν := by
    intro i
    by_cases h : ν = t i
    · simp [parP, dotP, h, dir_one]
    · simp [parP, dotP, h, dir_X]
  have sd : (sliceC t π X ν).map (dir x v) =
      Matrix.diagonal (fun a ↦ dotP v a.1 ν) + parZ t π v ν := by
    ext a c
    have z : dir x v (parZ t π X ν a c) = parZ t π v ν a c := by
      by_cases h : Slice t π (a, c, ν) <;> simp [parZ, h, dir_X, dir_zero]
    by_cases h : a = c
    · subst h
      simp [sliceC, dir_add, pd, z]
    · simp [sliceC, h, z]
  change (frameC t π X ν).map (dir x v) a c = _
  rw [frameC, dir_matrix_mul, dir_matrix_mul, Matrix.map_mul, gv, kv, sv, gd, kd, sd]
  simp only [Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply, Matrix.of_apply]
  ring

/-! ### Rows without a slice coordinate -/

theorem not_slice_norm {a c : Ix n} (h : a.1 = c.1) : ¬Slice t π (a, c, t a.1) := by
  simp [Slice, h]

theorem not_slice_zero (i : Fin n) (ν : Fin r) (h : 0 < 9 * (i.val + 1)) :
    ¬Slice t π (⟨i, ⟨0, h⟩⟩, ⟨i, ⟨0, h⟩⟩, ν) := by
  simp [Slice]

theorem not_slice_fst {a c : Ix n} (h : a.1 ≠ c.1) : ¬Slice t π (a, c, (π a.1 c.1).1) := by
  simp [Slice, h]

theorem not_slice_snd {a c : Ix n} (h : a.1 ≠ c.1) : ¬Slice t π (a, c, (π a.1 c.1).2) := by
  simp [Slice, h]

theorem parZ_of_not {v : Par t π → ℚ} {a c : Ix n} {ν : Fin r} (h : ¬Slice t π (a, c, ν)) :
    parZ t π v ν a c = 0 := by
  simp [parZ, h]

/-! ### Injectivity -/

theorem eq_zero_of_formula (hP : ∀ i, P i (t i) = 1) (hr : IsRows P π) (v : Par t π → ℚ)
    (hB : ∀ q, v (.inl q) = 0)
    (h : ∀ a c ν, parG t π v a c * P c.1 ν + (if a = c then dotP v a.1 ν else 0) +
      parZ t π v ν a c + P a.1 ν * dotK v a c = 0) : v = 0 := by
  have hgk : ∀ a c, parG t π v a c = 0 ∧ dotK v a c = 0 := by
    intro a c
    by_cases hac : a.1 = c.1
    · have k : dotK v a c = 0 := by simp [dotK, hac]
      have p : dotP v a.1 (t a.1) = 0 := by simp [dotP]
      have := h a c (t a.1)
      rw [parZ_of_not (not_slice_norm hac), k, p, ← hac, hP] at this
      exact ⟨by simpa using this, k⟩
    · have ne : a ≠ c := fun e ↦ hac (e ▸ rfl)
      have h1 := h a c (π a.1 c.1).1
      have h2 := h a c (π a.1 c.1).2
      rw [parZ_of_not (not_slice_fst hac), ite_eq_right ne] at h1
      rw [parZ_of_not (not_slice_snd hac), ite_eq_right ne] at h2
      have d := hr _ _ hac
      constructor
      · refine (mul_eq_zero.mp ?_).resolve_right d
        linear_combination P a.1 (π a.1 c.1).1 * h2 - P a.1 (π a.1 c.1).2 * h1
      · refine (mul_eq_zero.mp ?_).resolve_right d
        linear_combination P c.1 (π a.1 c.1).2 * h1 - P c.1 (π a.1 c.1).1 * h2
  have hp : ∀ i ν, dotP v i ν = 0 := by
    intro i ν
    by_cases hν : ν = t i
    · simp [dotP, hν]
    · have pos : 0 < 9 * (i.val + 1) := by omega
      have := h ⟨i, ⟨0, pos⟩⟩ ⟨i, ⟨0, pos⟩⟩ ν
      rw [parZ_of_not (not_slice_zero i ν pos), (hgk _ _).1, (hgk _ _).2] at this
      simpa using this
  funext q
  rcases q with q | ⟨⟨i, ν⟩, hq⟩ | ⟨a, c⟩ | ⟨⟨a, c⟩, hq⟩ | ⟨⟨a, c, ν⟩, hq⟩
  · exact hB q
  · have := hp i ν
    rwa [dotP, dite_eq_left hq] at this
  · exact (hgk a c).1
  · have := (hgk a c).2
    rwa [dotK, dite_eq_left hq] at this
  · have := h a c ν
    simpa [(hgk a c).1, (hgk a c).2, hp, parZ, hq] using this

/-! ### Surjectivity -/

/-- The frame of `V` solving for the target `T`. -/
def solG (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r)
    (P : Fin n → Fin r → ℚ) (T : Ix n → Ix n → Fin r → ℚ) (a c : Ix n) : ℚ :=
  if a.1 = c.1 then T a c (t a.1) else
    (P a.1 (π a.1 c.1).1 * T a c (π a.1 c.1).2 - P a.1 (π a.1 c.1).2 * T a c (π a.1 c.1).1) /
      (P a.1 (π a.1 c.1).1 * P c.1 (π a.1 c.1).2 - P a.1 (π a.1 c.1).2 * P c.1 (π a.1 c.1).1)

/-- The frame of `W` solving for the target `T`. -/
def solK (π : Fin n → Fin n → Fin r × Fin r)
    (P : Fin n → Fin r → ℚ) (T : Ix n → Ix n → Fin r → ℚ) (a c : Ix n) : ℚ :=
  if a.1 = c.1 then 0 else
    (T a c (π a.1 c.1).1 * P c.1 (π a.1 c.1).2 - T a c (π a.1 c.1).2 * P c.1 (π a.1 c.1).1) /
      (P a.1 (π a.1 c.1).1 * P c.1 (π a.1 c.1).2 - P a.1 (π a.1 c.1).2 * P c.1 (π a.1 c.1).1)

/-- The points solving for the target `T`, read off the entry `(0, 0)`. -/
def solP (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r)
    (P : Fin n → Fin r → ℚ) (T : Ix n → Ix n → Fin r → ℚ) (i : Fin n) (ν : Fin r) : ℚ :=
  if ν = t i then 0 else
    let a : Ix n := ⟨i, ⟨0, by omega⟩⟩
    T a a ν - solG t π P T a a * P i ν

/-- The preimage of first bracket `B` and second bracket `T`. -/
def sol (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r)
    (P : Fin n → Fin r → ℚ) (T : Ix n → Ix n → Fin r → ℚ) (B : Ix n × Ix n × Ix n → ℚ) : Par t π → ℚ
  | .inl q => B q
  | .inr (.inl q) => solP t π P T q.1.1 q.1.2
  | .inr (.inr (.inl q)) => solG t π P T q.1 q.2
  | .inr (.inr (.inr (.inl q))) => solK π P T q.1.1 q.1.2
  | .inr (.inr (.inr (.inr q))) =>
    let a := q.1.1
    let c := q.1.2.1
    let ν := q.1.2.2
    T a c ν - solG t π P T a c * P c.1 ν - (if a = c then solP t π P T a.1 ν else 0) -
      P a.1 ν * solK π P T a c

theorem sol_formula (hP : ∀ i, P i (t i) = 1) (hr : IsRows P π) (T : Ix n → Ix n → Fin r → ℚ)
    (B : Ix n × Ix n × Ix n → ℚ) (a c : Ix n) (ν : Fin r) :
    parG t π (sol t π P T B) a c * P c.1 ν +
      (if a = c then dotP (sol t π P T B) a.1 ν else 0) + parZ t π (sol t π P T B) ν a c +
      P a.1 ν * dotK (sol t π P T B) a c = T a c ν := by
  have g : parG t π (sol t π P T B) a c = solG t π P T a c := rfl
  have p : dotP (sol t π P T B) a.1 ν = solP t π P T a.1 ν := by
    by_cases h : ν = t a.1 <;> simp [dotP, sol, solP, h]
  have k : dotK (sol t π P T B) a c = solK π P T a c := by
    by_cases h : a.1 = c.1 <;> simp [dotK, sol, solK, h]
  rw [g, p, k]
  by_cases hs : Slice t π (a, c, ν)
  · simp only [parZ, Matrix.of_apply, dite_eq_left hs, sol]
    ring
  rw [parZ_of_not hs]
  by_cases hac : a.1 = c.1
  · have k0 : solK π P T a c = 0 := ite_eq_left hac
    rw [k0]
    by_cases hν : ν = t a.1
    · have p0 : solP t π P T a.1 ν = 0 := ite_eq_left hν
      have g0 : solG t π P T a c = T a c ν := by rw [hν]; exact ite_eq_left hac
      rw [p0, g0, ← hac, hν, hP]
      simp
    · obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := c
      obtain rfl : i = j := hac
      have h0 : x.val = 0 ∧ y.val = 0 := by simpa [Slice, hν] using hs
      obtain rfl : x = y := Fin.ext (h0.1.trans h0.2.symm)
      obtain rfl : x = ⟨0, Nat.mul_pos (by norm_num) (Nat.succ_pos _)⟩ := Fin.ext h0.1
      rw [ite_eq_left rfl, solP, ite_eq_right hν]
      ring
  · have ne : a ≠ c := fun e ↦ hac (e ▸ rfl)
    have d := hr _ _ hac
    have hν : ν = (π a.1 c.1).1 ∨ ν = (π a.1 c.1).2 := by
      simpa only [Slice, ite_eq_right hac, not_and_or, not_not] using hs
    rw [ite_eq_right ne, solG, solK, ite_eq_right hac, ite_eq_right hac]
    rcases hν with rfl | rfl <;> field_simp <;> ring

/-! ### The theorem -/

theorem frameDeriv : FrameDeriv := by
  intro n r P t π b L S
  have hP := S.config.norm
  constructor
  · intro v v' e
    have sub : deriv (frame t π) (mark P t π b L) (v - v') = 0 := by
      have : deriv (frame t π) (mark P t π b L) (v - v') =
          deriv (frame t π) (mark P t π b L) v - deriv (frame t π) (mark P t π b L) v' := by
        funext i
        simp [deriv, mul_sub, Finset.sum_sub_distrib]
      rw [this, e, sub_self]
    refine sub_eq_zero.mp (eq_zero_of_formula hP S.rows _ (fun q ↦ ?_) fun a c ν ↦ ?_)
    · exact (deriv_inl (P := P) (b := b) (L := L) _ q).symm.trans (congrFun sub _)
    · exact (deriv_inr (b := b) (L := L) hP _ a c ν).symm.trans (congrFun sub _)
  · intro w
    refine ⟨sol t π P (fun a c ν ↦ w (.inr (a, c, ν))) (fun q ↦ w (.inl q)), funext fun i ↦ ?_⟩
    rcases i with q | ⟨a, c, ν⟩
    · exact deriv_inl _ q
    · rw [deriv_inr hP]
      exact sol_formula hP S.rows _ _ a c ν

end Threshold
