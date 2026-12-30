import Mathlib

/-!
# Graded chains: definitions and elementary facts

Informal proof: `papers/chain/main.tex`. `del` is `Δ f n = f n - f (n+1)` and
`dl k` its `k`-th iterate, for functions on `ℕ` or `ℤ`.
-/

namespace Chain

open Finset

section Diff
variable {ι : Type*} [AddCommMonoidWithOne ι] {R : Type*} [CommRing R]

/-- `Δ f n = f n - f (n+1)`. -/
def del (f : ι → R) : ι → R := fun n => f n - f (n + 1)

/-- `Δ^k`. -/
def dl (k : ℕ) (f : ι → R) : ι → R := del^[k] f

@[simp] lemma dl_zero (f : ι → R) : dl 0 f = f := rfl

lemma dl_succ (k : ℕ) (f : ι → R) (n : ι) : dl (k + 1) f n = dl k f n - dl k f (n + 1) := by
  simp only [dl, Function.iterate_succ_apply', del]

lemma dl_one (f : ι → R) (n : ι) : dl 1 f n = f n - f (n + 1) := by
  simp [dl_succ]

lemma dl_add (j k : ℕ) (f : ι → R) : dl (j + k) f = dl j (dl k f) := by
  simp only [dl, Function.iterate_add_apply]

lemma dl_shift (k : ℕ) (f : ι → R) (m n : ι) : dl k (fun i => f (i + m)) n = dl k f (n + m) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [dl_succ, dl_succ, ih, ih, add_right_comm]

lemma dl_congr {f g : ι → R} (k : ℕ) (n : ι) (h : ∀ i : ℕ, i ≤ k → f (n + i) = g (n + i)) :
    dl k f n = dl k g n := by
  induction k generalizing n with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    rw [dl_succ, dl_succ, ih n fun i hi => h i (by omega), ih (n + 1) fun i hi => ?_]
    have := h (i + 1) (by omega)
    push_cast at this
    rwa [add_right_comm, add_assoc]

lemma dl_sub (k : ℕ) (f g : ι → R) (n : ι) :
    dl k (fun i => f i - g i) n = dl k f n - dl k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [dl_succ, ih]; ring

lemma dl_fadd (k : ℕ) (f g : ι → R) (n : ι) :
    dl k (fun i => f i + g i) n = dl k f n + dl k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [dl_succ, ih]; ring

lemma dl_smul (k : ℕ) (c : R) (f : ι → R) (n : ι) :
    dl k (fun i => c * f i) n = c * dl k f n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [dl_succ, ih]; ring

lemma dl_eq_sum (k : ℕ) (f : ι → R) (n : ι) :
    dl k f n = ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : R) * f (n + (i : ι)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [dl_succ, ih, ih, sum_range_succ' _ (k + 1)]
    have h : ∑ i ∈ range (k + 1), (-1 : R) ^ (i + 1) * ((k + 1).choose (i + 1) : R) *
          f (n + ((i + 1 : ℕ) : ι))
        = ∑ i ∈ range (k + 1), (-1 : R) ^ (i + 1) * (k.choose (i + 1) : R) *
            f (n + ((i + 1 : ℕ) : ι))
          - ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : R) * f (n + 1 + (i : ι)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ]
      have : n + ((i + 1 : ℕ) : ι) = n + 1 + (i : ι) := by
        push_cast; rw [add_assoc, add_comm 1 (i : ι)]
      rw [this]; push_cast; ring
    have h2 := sum_range_succ (fun i => (-1 : R) ^ (i + 1) * (k.choose (i + 1) : R) *
      f (n + ((i + 1 : ℕ) : ι))) k
    rw [Nat.choose_succ_self] at h2
    rw [h, h2, sum_range_succ' (fun i => (-1 : R) ^ i * (k.choose i : R) * f (n + (i : ι)))]
    simp
    ring

lemma dl_map {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (f : ι → R) (n : ι) :
    dl k (fun i => φ (f i)) n = φ (dl k f n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [dl_succ, dl_succ, ih, ih, map_sub]

/-- The Jacobi identity for the pair `(e_q, e_{q+k})` on a graded module with coordinates `x`.
Equation (R) of the informal proof. -/
def Rel (q : ℕ) (b : ℕ → R) (x : ι → R) : Prop :=
  ∀ (n : ι) (k : ℕ), 1 ≤ k →
    x n * dl k x (n + (q : ι)) - dl k x n * x (n + ((q + k : ℕ) : ι)) + b k * dl (q + k) x n = 0

lemma Rel.shift {q : ℕ} {b : ℕ → R} {x : ι → R} (h : Rel q b x) (m : ι) :
    Rel q b (fun i => x (i + m)) := by
  intro n k hk
  have := h (n + m) k hk
  simp only [dl_shift]
  rw [add_right_comm n (q : ι) m, add_right_comm n ((q + k : ℕ) : ι) m]
  exact this

end Diff

/-- Restricting a bilateral sequence to a forward ray. -/
lemma dl_natCast {R : Type*} [CommRing R] (x : ℤ → R) (m : ℤ) (k n : ℕ) :
    dl k (fun i : ℕ => x (m + i)) n = dl k x (m + n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [dl_succ, dl_succ, ih, ih]; push_cast; rw [add_assoc]

lemma Rel.ray {R : Type*} [CommRing R] {q : ℕ} {b : ℕ → R} {x : ℤ → R} (h : Rel q b x) (m : ℤ) :
    Rel q b (fun i : ℕ => x (m + i)) := by
  intro n k hk
  have := h (m + n) k hk
  simp only [dl_natCast]
  push_cast at this ⊢
  simpa only [add_assoc] using this

lemma dl_neg_arg {R : Type*} [CommRing R] (x : ℤ → R) (k : ℕ) (n : ℤ) :
    dl k (fun i : ℤ => x (-i)) n = (-1) ^ k * dl k x (-n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [dl_succ, dl_succ, ih, ih]
    have e1 : -(n + 1) - (k : ℤ) = -n - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have e2 : -n - ((k + 1 : ℕ) : ℤ) + 1 = -n - (k : ℤ) := by push_cast; ring
    rw [e1, e2]; ring

/-- Reversal: `n ↦ (-1)^(q+1) x_{-n}` solves (R) with the same row. -/
lemma Rel.reverse {R : Type*} [CommRing R] {q : ℕ} {b : ℕ → R} {x : ℤ → R} (h : Rel q b x) :
    Rel q b (fun i : ℤ => (-1) ^ (q + 1) * x (-i)) := by
  intro n k hk
  have := h (-n - ((q + k : ℕ) : ℤ)) k hk
  simp only [dl_smul, dl_neg_arg]
  have e1 : -(n + (q : ℤ)) - (k : ℤ) = -n - ((q + k : ℕ) : ℤ) := by push_cast; ring
  have e2 : -(n + ((q + k : ℕ) : ℤ)) = -n - ((q + k : ℕ) : ℤ) := by ring
  have e3 : -n - ((q + k : ℕ) : ℤ) + (q : ℤ) = -n - (k : ℤ) := by push_cast; ring
  have e4 : -n - ((q + k : ℕ) : ℤ) + ((q + k : ℕ) : ℤ) = -n := by ring
  rw [e1, e2]
  rw [e3, e4] at this
  have s : ((-1 : R) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  have s2 : (-1 : R) ^ (q + k) = (-1) ^ q * (-1) ^ k := pow_add _ _ _
  rw [s2, pow_succ]
  linear_combination (-(-1) ^ k) * this +
    ((-1) ^ k * (x (-n) * dl k x (-n - ((q + k : ℕ) : ℤ))
      - dl k x (-n - (k : ℤ)) * x (-n - ((q + k : ℕ) : ℤ))
      - b k * dl (q + k) x (-n - ((q + k : ℕ) : ℤ)))) * s

/-- The rising factorial `z (z+1) ⋯ (z+m-1)`. -/
def rf {R : Type*} [CommRing R] (z : R) (m : ℕ) : R := ∏ i ∈ range m, (z + i)

/-- Structure constants `A(i,j) = Δ^i b_j`, `[e_{q+i}, e_{q+j}] = A(i,j) e_{2q+i+j}`:
antisymmetry and the Jacobi identity. -/
structure IsChain {K : Type*} [CommRing K] (q : ℕ) (b : ℕ → K) : Prop where
  skew : ∀ i j, dl i b j = -dl j b i
  jac : ∀ i j l, dl i b j * dl (q + i + j) b l + dl j b l * dl (q + j + l) b i
    + dl l b i * dl (q + l + i) b j = 0

/-- The three model rows: commuting, shift, Witt. -/
def IsModel {K : Type*} [Field K] (q : ℕ) (b : ℕ → K) : Prop :=
  b 0 = 0 ∧ ∃ c : K, (∀ j, 1 ≤ j → b j = 0) ∨ (∀ j, 1 ≤ j → b j = c) ∨
    ∀ j, 1 ≤ j → b j = c * j / rf ((j : K) + q - 1) q

section Chains
variable {K : Type*} [Field K] [CharZero K] {q : ℕ} {b : ℕ → K}

lemma IsChain.zero (h : IsChain q b) : b 0 = 0 := by
  have := h.skew 0 0
  simp only [dl_zero] at this
  exact self_eq_neg.mp this

omit [CharZero K] in
lemma IsChain.rel (h : IsChain q b) : Rel q b b := by
  intro n k _
  have h1 := h.jac 0 k n
  have h2 := h.skew (q + k + n) 0
  have h4 := h.skew n 0
  have h5 : dl k b (n + q) = -dl (q + n) b k := by rw [h.skew, add_comm n q]
  have h6 : b (n + (q + k)) = b (q + k + n) := by rw [add_comm]
  simp only [dl_zero, add_zero] at h1 h2 h4
  simp only [Nat.cast_id]
  rw [h5, h6]
  rw [h2, h4] at h1
  linear_combination h1

omit [CharZero K] in
/-- The subchain generated by `e_1` and `e_{q+a}`. -/
lemma IsChain.sub (h : IsChain q b) (a : ℕ) : IsChain (q + a) (fun j => dl a b (j + a)) := by
  have key : ∀ i j, dl i (fun j => dl a b (j + a)) j = dl (i + a) b (j + a) := by
    intro i j; rw [dl_shift, dl_add]
  constructor
  · intro i j; rw [key, key, h.skew]
  · intro i j l
    simp only [key]
    have := h.jac (i + a) (j + a) (l + a)
    have e : ∀ u v : ℕ, q + (u + a) + (v + a) = q + a + u + v + a := by intros; ring
    simpa only [e] using this

end Chains

section Places
variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] (A : ValuationSubring F)

/-- The constants embed into the residue field of a place containing them. -/
noncomputable def resHom (hA : ∀ c : K, algebraMap K F c ∈ A) : K →+* IsLocalRing.ResidueField A :=
  (IsLocalRing.residue A).comp ((algebraMap K F).codRestrict A.toSubring hA)

lemma charZero_residue (hA : ∀ c : K, algebraMap K F c ∈ A) :
    CharZero (IsLocalRing.ResidueField A) :=
  charZero_of_injective_ringHom (resHom A hA).injective

omit [CharZero K] in
/-- Nonzero constants are units at a place containing them. -/
lemma val_const (hA : ∀ c : K, algebraMap K F c ∈ A) {c : K} (hc : c ≠ 0) :
    A.valuation (algebraMap K F c) = 1 := by
  have h1 := (A.valuation_le_one_iff _).mpr (hA c)
  have h2 := (A.valuation_le_one_iff _).mpr (hA c⁻¹)
  have hne : algebraMap K F c ≠ 0 := by simpa using hc
  rw [map_inv₀, map_inv₀] at h2
  have hv : A.valuation (algebraMap K F c) ≠ 0 := by simpa using hne
  exact le_antisymm h1 (by simpa using (inv_le_one₀ (zero_lt_iff.mpr hv)).mp h2)

/-- At the place `A` all entries have a pole with the same leading term. -/
def Flat (x : ℤ → F) : Prop := x 0 ∉ A ∧ ∀ n, A.valuation (x n / x 0 - 1) < 1

end Places
end Chain
