import Chain.Algebra
import Chain.Tail
import Chain.Ratio

/-! # Actions: the density sequences

`X q z l = D (z + (q-1) l) / rf z q` with `D = rf q q`. The paper's `X_n(a, λ)` is
`X q (n + a) λ`. An action of the algebra with row `b` is a sequence `x` with `Rel q b x`. -/

namespace Action
open Chain Finset

section Ring
variable {K : Type*} [CommRing K]

lemma rf_succ (z : K) (m : ℕ) : rf z (m + 1) = rf z m * (z + m) := by
  rw [rf_add, rf_one]

lemma rf_succ' (z : K) (m : ℕ) : rf z (m + 1) = z * rf (z + 1) m := by
  rw [add_comm m 1, rf_add, rf_one]; simp

end Ring

section Field
variable {K : Type*} [Field K]

/-- The density coefficient at `z = n + a`. -/
def X (q : ℕ) (z l : K) : K := rf (q : K) q * (z + (q - 1) * l) / rf z q

lemma rf_ne_of {z : K} (h : ∀ i : ℕ, z + i ≠ 0) (m : ℕ) : rf z m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => h i

lemma dl_X {q : ℕ} {z l : K} (hz : ∀ i : ℕ, z + i ≠ 0) (k n : ℕ) :
    dl k (fun i : ℕ => X q (z + i) l) n * rf (z + n) (q + k) =
      rf (q : K) q * rf ((q : K) - 1) k * (z + n + (q + k - 1) * l) := by
  have hz' : ∀ n i : ℕ, z + n + i ≠ 0 := fun n i => by
    have := hz (n + i); push_cast at this; rwa [← add_assoc] at this
  induction k generalizing n with
  | zero =>
    rw [dl_zero, X, add_zero, div_mul_cancel₀ _ (rf_ne_of (hz' n) q)]
    simp [rf]
  | succ k ih =>
    have a := ih n
    have b := ih (n + 1)
    have e1 := rf_succ (z + n) (q + k)
    have e2 := rf_succ' (z + n) (q + k)
    rw [show z + ((n + 1 : ℕ) : K) = z + n + 1 by push_cast; ring] at b
    rw [dl_succ, sub_mul, ← add_assoc q k 1, rf_succ ((q : K) - 1) k]
    nth_rewrite 1 [e1]
    rw [e2]
    push_cast
    linear_combination (z + n + (q + k)) * a - (z + n) * b

variable [CharZero K]

lemma witt_mul {q : ℕ} (hq : 1 ≤ q) (k : ℕ) (hk : 1 ≤ k) :
    wittRow K q k * rf ((k : K) + q - 1) q = rf (q : K) q * k := by
  have : rf ((k : K) + q - 1) q ≠ 0 := by
    refine rf_ne_of (fun i => ?_) q
    have : ((k + q - 1 + i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show k + q - 1 + i = k + (q - 1) + i by omega] at this
    push_cast [Nat.cast_sub hq] at this
    rwa [add_sub_assoc]
  rw [wittRow, div_mul_cancel₀ _ this]

/-- The density sequences are Witt actions. -/
theorem rel_X {q : ℕ} (hq : 1 ≤ q) {z : K} (l : K) (hz : ∀ i : ℕ, z + i ≠ 0) :
    Rel q (wittRow K q) (fun i : ℕ => X q (z + i) l) := by
  intro n k hk
  simp only [Nat.cast_id]
  have hz' : ∀ n i : ℕ, z + n + i ≠ 0 := fun n i => by
    have := hz (n + i); push_cast at this; rwa [← add_assoc] at this
  have a1 := dl_X (q := q) (l := l) hz 0 n
  have a2 := dl_X (q := q) (l := l) hz k (n + q)
  have a3 := dl_X (q := q) (l := l) hz k n
  have a4 := dl_X (q := q) (l := l) hz 0 (n + (q + k))
  have a5 := dl_X (q := q) (l := l) hz (q + k) n
  have w := witt_mul (K := K) hq k hk
  have p : rf ((q : K) - 1) (q + k) = rf ((q : K) - 1) k * rf ((k : K) + q - 1) q := by
    rw [add_comm q k, rf_add]; congr 2; ring
  have r1 := rf_add (z + n) q (q + k)
  have r2 := rf_add (z + n) (q + k) q
  rw [show q + k + q = q + (q + k) by ring] at r2
  rw [dl_zero, add_zero] at a1 a4
  rw [p] at a5
  simp only [show rf ((q : K) - 1) 0 = 1 by simp [rf], mul_one, CharP.cast_eq_zero, add_zero]
    at a1 a4
  have c1 : z + ((n + q : ℕ) : K) = z + n + q := by push_cast; ring
  have c2 : z + ((n + (q + k) : ℕ) : K) = z + n + ((q + k : ℕ) : K) := by push_cast; ring
  rw [c1] at a2
  rw [c2] at a4
  refine (mul_eq_zero.mp (?_ : _ * rf (z + n) (q + (q + k)) = 0)).resolve_right (rf_ne_of (hz' n) _)
  set x : ℕ → K := fun i : ℕ => X q (z + i) l
  change x n * _ = _ at a1
  have e4 : x (n + (q + k)) = X q (z + n + ((q + k : ℕ) : K)) l := by
    change X q (z + ((n + (q + k) : ℕ) : K)) l = _
    rw [c2]
  rw [← e4] at a4
  set D := rf (q : K) q
  set P := rf ((q : K) - 1) k
  calc _ = (x n * rf (z + n) q) * (dl k x (n + q) * rf (z + n + q) (q + k))
        - (dl k x n * rf (z + n) (q + k)) * (x (n + (q + k)) * rf (z + n + ((q + k : ℕ) : K)) q)
        + wittRow K q k * (dl (q + k) x n * rf (z + n) (q + (q + k))) := by
        linear_combination x n * dl k x (n + q) * r1 - dl k x n * x (n + (q + k)) * r2
    _ = 0 := by
        rw [a1, a2, a3, a4, a5]
        push_cast
        linear_combination D * P * (z + n + (q + (q + k) - 1) * l) * w

end Field
end Action
