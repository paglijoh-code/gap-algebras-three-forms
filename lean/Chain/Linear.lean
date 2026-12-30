import Chain.Basic

/-! # P4, linear part: first-order deformations of the hypergeometric solution -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset

section Ring
variable {R : Type*} [CommRing R]

/-- `x_n Δ^k y_{n+q} - Δ^k x_n y_{n+q+k}`. -/
def BB (q k : ℕ) (x y : ℕ → R) (n : ℕ) : R := x n * dl k y (n + q) - dl k x n * y (n + (q + k))

lemma rel_iff {q : ℕ} {b x : ℕ → R} :
    Rel q b x ↔ ∀ n k, 1 ≤ k → BB q k x x n + b k * dl (q + k) x n = 0 := by
  simp only [Rel, BB, Nat.cast_id]

/-- `∏_{i<m} w (n+i)`, where `w n` will be `1/(z+n)`. -/
def fs (w : ℕ → R) (m n : ℕ) : R := ∏ i ∈ range m, w (n + i)

lemma fs_add (w : ℕ → R) (a b n : ℕ) : fs w (a + b) n = fs w a n * fs w b (n + a) := by
  simp only [fs, prod_range_add, add_assoc]

lemma fs_one (w : ℕ → R) (n : ℕ) : fs w 1 n = w n := by simp [fs]

lemma rf_add (z : R) (a b : ℕ) : rf z (a + b) = rf z a * rf (z + a) b := by
  simp only [rf, prod_range_add]; congr 1
  exact prod_congr rfl fun i _ => by push_cast; ring

lemma rf_one (z : R) : rf z 1 = z := by simp [rf]

variable {w : ℕ → R} {z : R} (hw : ∀ n : ℕ, w n * (z + n) = 1)
include hw

lemma fs_head (m n : ℕ) : fs w m (n + 1) = fs w (m + 1) n * (z + n) := by
  rw [add_comm m 1, fs_add, fs_one]; linear_combination -fs w m (n + 1) * hw n

lemma fs_last (m n : ℕ) : fs w m n = fs w (m + 1) n * (z + n + m) := by
  rw [fs_add, fs_one]
  have := hw (n + m)
  push_cast at this
  linear_combination -fs w m n * this

lemma fs_step (m n : ℕ) : fs w m (n + 1) * (z + n + m) = fs w m n * (z + n) := by
  rw [fs_head hw, fs_last hw m n]; ring

lemma dl_fs (m k n : ℕ) : dl k (fs w m) n = rf (m : R) k * fs w (m + k) n := by
  induction k generalizing n with
  | zero => simp [rf]
  | succ k ih =>
    rw [dl_succ, ih, ih, fs_head hw, fs_last hw (m + k) n, rf_add, rf_one, ← add_assoc m k 1]
    push_cast; ring

lemma BB_fs (q k n : ℕ) : BB q k (fs w q) (fs w q) n = 0 := by
  have a := fs_add w q (q + k) n
  have b := fs_add w (q + k) q n
  rw [add_comm (q + k) q, a] at b
  rw [BB, dl_fs hw, dl_fs hw]
  linear_combination rf (q : R) k * b

end Ring

section Field
variable {κ : Type*} [Field κ] [CharZero κ] {q : ℕ} {w : ℕ → κ} {z : κ}

/-- The linearization of (R) at `u`. -/
def LL (q k : ℕ) (u e : ℕ → κ) (n : ℕ) : κ := BB q k u e n + BB q k e u n

lemma LL_comb (k : ℕ) (u e f : ℕ → κ) (α β : κ) (n : ℕ) :
    LL q k u (fun i => α * e i + β * f i) n = α * LL q k u e n + β * LL q k u f n := by
  simp only [LL, BB, dl_fadd, dl_smul]; ring

lemma snd_dl (k : ℕ) (f : ℕ → DualNumber κ) (n : ℕ) :
    (dl k f n).snd = dl k (fun i => (f i).snd) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [dl_succ, ih]

lemma fst_dl (k : ℕ) (f : ℕ → DualNumber κ) (n : ℕ) :
    (dl k f n).fst = dl k (fun i => (f i).fst) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [dl_succ, ih]

/-- The derivative of the hypergeometric solution in its parameter. -/
lemma exists_deriv (hw : ∀ n : ℕ, w n * (z + n) = 1) : ∃ d : ℕ → κ,
    (∀ k n, LL q k (fs w q) d n = 0) ∧
    ∀ n : ℕ, d (n + 1) * (z + n + q) + fs w q (n + 1) = d n * (z + n) + fs w q n := by
  let w' : ℕ → DualNumber κ := fun n => TrivSqZeroExt.inl (w n) + TrivSqZeroExt.inr (-(w n) ^ 2)
  let z' : DualNumber κ := TrivSqZeroExt.inl z + TrivSqZeroExt.inr 1
  have hw' : ∀ n : ℕ, w' n * (z' + n) = 1 := by
    intro n
    ext
    · simpa [w', z'] using hw n
    · simp [w', z']; linear_combination -w n * hw n
  have hf : ∀ m n, (fs w' m n).fst = fs w m n := by
    intro m n
    induction m with
    | zero => simp [fs]
    | succ m ih => rw [fs_add, fs_add, fs_one, fs_one, TrivSqZeroExt.fst_mul, ih]; simp [w']
  refine ⟨fun n => (fs w' q n).snd, fun k n => ?_, fun n => ?_⟩
  · have := congrArg TrivSqZeroExt.snd (BB_fs hw' q k n)
    simp only [BB, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_mul, snd_dl, fst_dl, hf,
      TrivSqZeroExt.snd_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
    simp only [LL, BB]
    have e : (fun i => fs w q i) = fs w q := rfl
    rw [e] at this
    linear_combination this
  · have := congrArg TrivSqZeroExt.snd (fs_step hw' q n)
    simp [z', hf] at this
    linear_combination this

lemma rf_nat_ne {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : rf (m : κ) k ≠ 0 := by
  rw [rf, prod_ne_zero_iff]; intro i _; exact_mod_cast (by omega : m + i ≠ 0)

lemma fs_ne (hw : ∀ n : ℕ, w n * (z + n) = 1) (m n : ℕ) : fs w m n ≠ 0 := by
  rw [fs, prod_ne_zero_iff]; intro i _; exact left_ne_zero_of_mul_eq_one (hw _)

lemma key_aux {p k A c X Y : κ} (r2 : A * (p + k) = p * c) (r3 : X * (k + p + (p + 1)) = (k + p) * Y)
    (n1 : p + k ≠ 0) (n2 : X ≠ 0) :
    (p + 1) * A - (p + 1 + k) * c = -(k / X) * (c * Y) := by
  have h : k / X * X = k := div_mul_cancel₀ _ n2
  refine mul_left_cancel₀ (mul_ne_zero n1 n2) ?_
  linear_combination X * (p + 1) * r2 - k * c * r3 + (p + k) * c * Y * h

/-- The Witt direction. -/
lemma LL_witt (hq : 2 ≤ q) (hw : ∀ n : ℕ, w n * (z + n) = 1) {k : ℕ} (n : ℕ) :
    LL q k (fs w q) (fun n => (z + n) * fs w q n) n =
      -(k / rf ((k : κ) + q - 1) q) * dl (q + k) (fs w q) n := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have v : (fun n : ℕ => (z + n) * fs w (p + 1) n) = fun n => fs w p (n + 1) :=
    funext fun n => by rw [fs_head hw]; ring
  have dv : ∀ n, dl k (fun n : ℕ => (z + n) * fs w (p + 1) n) n
      = rf (p : κ) k * ((z + n) * fs w (p + 1 + k) n) := fun n => by
    rw [v, dl_shift, dl_fs hw, fs_head hw, show p + k + 1 = p + 1 + k by ring]; ring
  have a := fs_add w (p + 1) (p + 1 + k) n
  have b := fs_add w (p + 1 + k) (p + 1) n
  rw [add_comm (p + 1 + k) (p + 1)] at b
  simp only [LL, BB, dv, dl_fs hw]
  have r1 : rf ((p + 1 : ℕ) : κ) (p + 1 + k) =
      rf ((p + 1 : ℕ) : κ) k * rf ((k : κ) + (p + 1 : ℕ)) (p + 1) := by
    rw [add_comm (p + 1) k, rf_add, add_comm (k : κ)]
  have r2 : rf (p : κ) k * (p + k) = p * rf ((p + 1 : ℕ) : κ) k := by
    have h1 := rf_add (p : κ) k 1
    have h2 := rf_add (p : κ) 1 k
    rw [rf_one] at h1 h2
    rw [← h1, add_comm k 1, h2]; push_cast; rfl
  have r3 : rf ((k : κ) + (p + 1 : ℕ) - 1) (p + 1) * (k + p + (p + 1)) =
      (k + p) * rf ((k : κ) + (p + 1 : ℕ)) (p + 1) := by
    have h1 := rf_add ((k : κ) + p) (p + 1) 1
    have h2 := rf_add ((k : κ) + p) 1 (p + 1)
    rw [rf_one] at h1 h2
    have e1 : (k : κ) + (p + 1 : ℕ) - 1 = k + p := by push_cast; ring
    have e2 : (k : κ) + (p + 1 : ℕ) = k + p + 1 := by push_cast; ring
    rw [add_comm 1 (p + 1), h1] at h2
    rw [e1, e2]; push_cast at h2 ⊢; linear_combination h2
  have n1 : (p : κ) + k ≠ 0 := by exact_mod_cast (by omega : p + k ≠ 0)
  have n2 : rf ((k : κ) + (p + 1 : ℕ) - 1) (p + 1) ≠ 0 := by
    have e1 : (k : κ) + (p + 1 : ℕ) - 1 = ((k + p : ℕ) : κ) := by push_cast; ring
    rw [e1]; exact rf_nat_ne (by omega) _
  rw [r1]
  have key : ((p + 1 : ℕ) : κ) * rf (p : κ) k - ((p + 1 : ℕ) + k) * rf ((p + 1 : ℕ) : κ) k =
      -(k / rf ((k : κ) + (p + 1 : ℕ) - 1) (p + 1)) *
        (rf ((p + 1 : ℕ) : κ) k * rf ((k : κ) + (p + 1 : ℕ)) (p + 1)) := by
    have := key_aux r2 r3 n1 n2
    push_cast at this ⊢; exact this
  push_cast at key ⊢
  linear_combination (fs w (p + 1 + (p + 1 + k)) n) * key
    - ((z + n) * rf ((p : κ) + 1) k + rf (p : κ) k * (z + n + (p + 1))) * a
    + (rf (p : κ) k * (z + n) + rf ((p : κ) + 1) k * (z + n + (p + 1 + k))) * b

lemma dl_three (f : ℕ → κ) (n : ℕ) :
    dl 3 f n = f n - 3 * f (n + 1) + 3 * f (n + 2) - f (n + 3) := by
  simp only [dl_succ, dl_zero, add_assoc]; norm_num; ring

lemma alg_one {a Q u v g g1 h h1 u1 v1 : κ} (hu : u1 * (a + Q) = u * a)
    (hv : v1 * (a + 2 * Q) = v * (a + Q)) :
    (u * (v * h - v1 * h1) - (u - u1) * (v1 * h1) + (u * g * (v - v1) - (u * g - u1 * g1) * v1)) *
      ((a + Q) * (a + 2 * Q)) =
    u * v * ((a + Q) * (a + 2 * Q) * (h - h1) - a * (a + Q) * (g - g1)) := by
  linear_combination (h1 + g1) * (v1 * (a + 2 * Q) * hu + u * a * hv)
    - 2 * u * (h1 + g) * (a + Q) * hv

lemma alg_three {a A C Q u v g h U V W : κ} (hA : A = a + Q) (hC : C = a + 2 * Q)
    (a0 : a ≠ 0) (a1 : a + 1 ≠ 0) (a2 : a + 2 ≠ 0)
    (b0 : A ≠ 0) (b1 : A + 1 ≠ 0) (b2 : A + 2 ≠ 0)
    (c0 : C ≠ 0) (c1 : C + 1 ≠ 0) (c2 : C + 2 ≠ 0)
    {u1 u2 u3 v1 v2 v3 g1 g2 g3 h1 h2 h3 : κ}
    (hu1 : u1 * A = u * a) (hu2 : u2 * (A + 1) = u1 * (a + 1)) (hu3 : u3 * (A + 2) = u2 * (a + 2))
    (hv1 : v1 * C = v * A) (hv2 : v2 * (C + 1) = v1 * (A + 1)) (hv3 : v3 * (C + 2) = v2 * (A + 2))
    (hg1 : U = a * A * (g - g1)) (hg2 : V = (a + 1) * (A + 1) * (g1 - g2))
    (hg3 : W = (a + 2) * (A + 2) * (g2 - g3))
    (hh1 : U = A * C * (h - h1)) (hh2 : V = (A + 1) * (C + 1) * (h1 - h2))
    (hh3 : W = (A + 2) * (C + 2) * (h2 - h3)) :
    (u * (v * h - 3 * (v1 * h1) + 3 * (v2 * h2) - v3 * h3) -
      (u - 3 * u1 + 3 * u2 - u3) * (v3 * h3) +
      (u * g * (v - 3 * v1 + 3 * v2 - v3) -
        (u * g - 3 * (u1 * g1) + 3 * (u2 * g2) - u3 * g3) * v3)) * (C * (C + 1) * (C + 2)) =
    u * v * (Q * (U - 2 * V + W)) := by
  obtain ⟨p, hp⟩ : ∃ p, u = p * (A * (A + 1) * (A + 2)) :=
    ⟨u / (A * (A + 1) * (A + 2)), (div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero b0 b1) b2)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, v = r * (C * (C + 1) * (C + 2)) :=
    ⟨v / (C * (C + 1) * (C + 2)), (div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero c0 c1) c2)).symm⟩
  obtain ⟨X, hX⟩ : ∃ X, U = X * (a * A * C) :=
    ⟨U / (a * A * C), (div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero a0 b0) c0)).symm⟩
  obtain ⟨Y, hY⟩ : ∃ Y, V = Y * ((a + 1) * (A + 1) * (C + 1)) :=
    ⟨V / ((a + 1) * (A + 1) * (C + 1)),
      (div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero a1 b1) c1)).symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, W = Z * ((a + 2) * (A + 2) * (C + 2)) :=
    ⟨W / ((a + 2) * (A + 2) * (C + 2)),
      (div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero a2 b2) c2)).symm⟩
  subst hp hr hX hY hZ
  have eu1 : u1 = p * a * (A + 1) * (A + 2) := mul_right_cancel₀ b0 (by linear_combination hu1)
  subst eu1
  have eu2 : u2 = p * a * (a + 1) * (A + 2) := mul_right_cancel₀ b1 (by linear_combination hu2)
  subst eu2
  have eu3 : u3 = p * a * (a + 1) * (a + 2) := mul_right_cancel₀ b2 (by linear_combination hu3)
  subst eu3
  have ev1 : v1 = r * A * (C + 1) * (C + 2) := mul_right_cancel₀ c0 (by linear_combination hv1)
  subst ev1
  have ev2 : v2 = r * A * (A + 1) * (C + 2) := mul_right_cancel₀ c1 (by linear_combination hv2)
  subst ev2
  have ev3 : v3 = r * A * (A + 1) * (A + 2) := mul_right_cancel₀ c2 (by linear_combination hv3)
  subst ev3
  have eg1 : g1 = g - X * C := mul_left_cancel₀ (mul_ne_zero a0 b0) (by linear_combination hg1)
  subst eg1
  have eg2 : g2 = g - X * C - Y * (C + 1) :=
    mul_left_cancel₀ (mul_ne_zero a1 b1) (by linear_combination hg2)
  subst eg2
  have eg3 : g3 = g - X * C - Y * (C + 1) - Z * (C + 2) :=
    mul_left_cancel₀ (mul_ne_zero a2 b2) (by linear_combination hg3)
  subst eg3
  have eh1 : h1 = h - X * a := mul_left_cancel₀ (mul_ne_zero b0 c0) (by linear_combination hh1)
  subst eh1
  have eh2 : h2 = h - X * a - Y * (a + 1) :=
    mul_left_cancel₀ (mul_ne_zero b1 c1) (by linear_combination hh2)
  subst eh2
  have eh3 : h3 = h - X * a - Y * (a + 1) - Z * (a + 2) :=
    mul_left_cancel₀ (mul_ne_zero b2 c2) (by linear_combination hh3)
  subst eh3
  subst hA hC
  ring

/-- Homogeneous first-order deformations are combinations of `u` and its derivative. -/
lemma homog (hq : 2 ≤ q) (hw : ∀ n : ℕ, w n * (z + n) = 1) {e d : ℕ → κ}
    (hd : ∀ n : ℕ, d (n + 1) * (z + n + q) + fs w q (n + 1) = d n * (z + n) + fs w q n)
    (h1 : ∀ n, LL q 1 (fs w q) e n = 0) {B : κ}
    (h3 : ∀ n, LL q 3 (fs w q) e n + B * dl (q + 3) (fs w q) n = 0) :
    ∃ α β : κ, ∀ n, e n = α * fs w q n + β * d n := by
  have hz : ∀ n : ℕ, z + n ≠ 0 := fun n => right_ne_zero_of_mul_eq_one (hw n)
  have hu := fs_ne hw q
  have hQ : (q : κ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  set u := fs w q with hudef
  have us : ∀ n : ℕ, u (n + 1) = u n * (z + n) / (z + n + q) := fun n => by
    have : z + n + q ≠ 0 := by have := hz (n + q); push_cast at this; rwa [← add_assoc] at this
    rw [eq_div_iff this]; exact fs_step hw q n
  obtain ⟨g, hg⟩ : ∃ g : ℕ → κ, ∀ n, e n = u n * g n :=
    ⟨fun n => e n / u n, fun n => (mul_div_cancel₀ _ (hu n)).symm⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → κ, ∀ n : ℕ, U n = (z + n) * (z + n + q) * (g n - g (n + 1)) :=
    ⟨_, fun _ => rfl⟩
  have nz : ∀ n i j : ℕ, z + n + i * q + j ≠ 0 := fun n i j => by
    have := hz (n + i * q + j); push_cast at this; convert this using 1; ring
  have per : ∀ n, U (n + q) = U n := by
    intro n
    have a0 : z + n + q ≠ 0 := by simpa using nz n 1 0
    have b0 : z + n + 2 * q ≠ 0 := by simpa using nz n 2 0
    have h := h1 n
    have e0 : u (n + 1) * (z + n + q) = u n * (z + n) := fs_step hw q n
    have e1 : u (n + q + 1) * (z + n + 2 * q) = u (n + q) * (z + n + q) := by
      have := fs_step hw q (n + q); push_cast at this; linear_combination this
    simp only [LL, BB, dl_one, hg, ← add_assoc] at h
    have a := alg_one (g := g n) (g1 := g (n + 1)) (h := g (n + q)) (h1 := g (n + q + 1)) e0 e1
    rw [h, zero_mul, eq_comm, mul_eq_zero, or_iff_right (mul_ne_zero (hu _) (hu _))] at a
    rw [hU, hU]; push_cast; linear_combination a
  have gs : ∀ n : ℕ, g (n + 1) = g n - U n / ((z + n) * (z + n + q)) := fun n => by
    have a0 : z + n + q ≠ 0 := by simpa using nz n 1 0
    rw [hU, mul_div_cancel_left₀ _ (mul_ne_zero (hz n) a0)]; ring
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, U n - 2 * U (n + 1) + U (n + 2) = K := by
    refine ⟨-B * rf (q : κ) (q + 3) / q, fun n => ?_⟩
    have a0 := hz n
    have a1 : z + n + 1 ≠ 0 := by simpa using nz n 0 1
    have a2 : z + n + 2 ≠ 0 := by simpa using nz n 0 2
    have b0 : z + n + q ≠ 0 := by simpa using nz n 1 0
    have b1 : z + n + q + 1 ≠ 0 := by simpa using nz n 1 1
    have b2 : z + n + q + 2 ≠ 0 := by simpa using nz n 1 2
    have c0 : z + n + 2 * q ≠ 0 := by simpa using nz n 2 0
    have c1 : z + n + 2 * q + 1 ≠ 0 := by simpa using nz n 2 1
    have c2 : z + n + 2 * q + 2 ≠ 0 := by simpa using nz n 2 2
    have st : ∀ m : ℕ, u (m + 1) * (z + m + q) = u m * (z + m) := fs_step hw q
    have a := alg_three (a := z + n) (Q := q) (u := u n) (v := u (n + q)) (g := g n) (h := g (n + q))
      (u1 := u (n + 1)) (u2 := u (n + 2)) (u3 := u (n + 3))
      (v1 := u (n + q + 1)) (v2 := u (n + q + 2)) (v3 := u (n + q + 3)) (U := U n)
      (V := U (n + 1)) (W := U (n + 2)) rfl rfl a0 a1 a2 b0 b1 b2 c0 c1 c2
      (g1 := g (n + 1)) (g2 := g (n + 2)) (g3 := g (n + 3))
      (h1 := g (n + q + 1)) (h2 := g (n + q + 2)) (h3 := g (n + q + 3))
      (st n) (by have := st (n + 1); push_cast at this; linear_combination this)
      (by have := st (n + 2); push_cast at this; linear_combination this)
      (by have := st (n + q); push_cast at this; linear_combination this)
      (by have := st (n + q + 1); push_cast at this; linear_combination this)
      (by have := st (n + q + 2); push_cast at this; linear_combination this)
      (hU n) (by rw [hU]; push_cast; ring) (by rw [hU]; push_cast; ring)
      (by rw [← per, hU]; push_cast; ring)
      (by rw [← per, show n + 1 + q = n + q + 1 by ring, hU]; push_cast; ring)
      (by rw [← per, show n + 2 + q = n + q + 2 by ring, hU]; push_cast; ring)
    have h := h3 n
    have t : dl (q + 3) u n * ((z + n + 2 * q) * (z + n + 2 * q + 1) * (z + n + 2 * q + 2)) =
        rf (q : κ) (q + 3) * (u n * u (n + q)) := by
      have s0 := fs_last hw (q + q) n
      have s1 := fs_last hw (q + q + 1) n
      have s2 := fs_last hw (q + q + 2) n
      have s3 := fs_add w q q n
      push_cast at s0 s1 s2
      rw [hudef, dl_fs hw, ← s3, s0, s1, s2, ← add_assoc]; ring
    simp only [LL, BB, dl_three, hg, ← add_assoc] at h
    rw [eq_div_iff hQ]
    refine mul_left_cancel₀ (mul_ne_zero (hu n) (hu (n + q))) ?_
    linear_combination (z + n + 2 * q) * (z + n + 2 * q + 1) * (z + n + 2 * q + 2) * h - a - B * t
  have D : ∀ n : ℕ, U n - U (n + 1) = U 0 - U 1 - n * K := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; linear_combination ih - hK n
  have K0 : K = 0 := by
    have h := D q
    have p0 := per 0
    have p1 := per 1
    rw [zero_add] at p0
    rw [add_comm 1 q] at p1
    rw [p0, p1] at h
    exact (mul_eq_zero.1 (by linear_combination h : (q : κ) * K = 0)).resolve_left hQ
  have F : ∀ n : ℕ, U n = U 0 - n * (U 0 - U 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := D n; rw [K0] at this; push_cast; linear_combination ih - this
  have U1 : U 0 - U 1 = 0 := by
    have h := F q
    have p0 := per 0
    rw [zero_add] at p0
    exact (mul_eq_zero.1 (by linear_combination h - p0 : (q : κ) * (U 0 - U 1) = 0)).resolve_left hQ
  have cst : ∀ n, U n = U 0 := fun n => by rw [F n, U1]; ring
  refine ⟨g 0 + U 0 / q * d 0 / u 0, -(U 0 / q), fun n => ?_⟩
  induction n with
  | zero => rw [hg]; have := hu 0; field_simp; ring
  | succ n ih =>
    have a0 := hz n
    have b0 : z + n + q ≠ 0 := by simpa using nz n 1 0
    have h := hd n
    have hs := us n
    have e1 : e (n + 1) * (z + n + q) = e n * (z + n) - U 0 * u n / (z + n + q) := by
      rw [hg, hg, gs, cst, hs]; field_simp
    have e2 : u (n + 1) = u n - q * u n / (z + n + q) := by rw [hs]; field_simp; ring
    have e3 : u (n + 1) * (z + n + q) = u n * (z + n) := by rw [hs]; field_simp
    have e4 : U 0 / q * (q * u n / (z + n + q)) = U 0 * u n / (z + n + q) := by field_simp
    refine mul_right_cancel₀ b0 ?_
    linear_combination e1 + (z + n) * ih - (g 0 + U 0 / q * d 0 / u 0) * e3 + U 0 / q * h
      - U 0 / q * e2 + e4

/-- Every solution of the linearized system has the Witt right-hand side. -/
theorem linear_lemma (hq : 2 ≤ q) (hw : ∀ n : ℕ, w n * (z + n) = 1) {e B : ℕ → κ}
    (h : ∀ n k, 1 ≤ k → LL q k (fs w q) e n + B k * dl (q + k) (fs w q) n = 0) :
    (∃ σ, ∀ k : ℕ, 1 ≤ k → B k = σ * (k / rf ((k : κ) + q - 1) q)) ∧
    (B 1 = 0 → e 0 = 0 → e 1 = 0 → ∀ n, e n = 0) := by
  obtain ⟨d, d1, d2⟩ := exists_deriv (q := q) hw
  have rne : ∀ k : ℕ, 1 ≤ k → rf ((k : κ) + q - 1) q ≠ 0 := fun k hk => by
    have : (k : κ) + q - 1 = ((k + q - 1 : ℕ) : κ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; exact rf_nat_ne (by omega) _
  have dne : ∀ k n, dl (q + k) (fs w q) n ≠ 0 := fun k n => by
    rw [dl_fs hw]; exact mul_ne_zero (rf_nat_ne (by omega) _) (fs_ne hw _ _)
  obtain ⟨σ, hσ⟩ : ∃ σ, B 1 = σ * (1 / rf ((1 : κ) + q - 1) q) :=
    ⟨B 1 * rf ((1 : κ) + q - 1) q, by have := rne 1 le_rfl; push_cast at this; field_simp⟩
  have h' : ∀ n k, 1 ≤ k → LL q k (fs w q) (fun i => 1 * e i + (-σ) * ((z + i) * fs w q i)) n +
      (B k - σ * (k / rf ((k : κ) + q - 1) q)) * dl (q + k) (fs w q) n = 0 := fun n k hk => by
    rw [LL_comb, LL_witt hq hw]; linear_combination h n k hk
  obtain ⟨α, β, hab⟩ := homog hq hw d2 (e := fun i => 1 * e i + (-σ) * ((z + i) * fs w q i))
    (fun n => by have := h' n 1 le_rfl; push_cast at this; rw [hσ] at this
                 linear_combination this) (fun n => h' n 3 (by omega))
  refine ⟨⟨σ, fun k hk => ?_⟩, fun b1 e0 e1 => ?_⟩
  · have := h' 0 k hk
    rw [funext hab, LL_comb, d1] at this
    have z0 : LL q k (fs w q) (fs w q) 0 = 0 := by rw [LL, BB_fs hw]; ring
    rw [z0] at this
    have := (mul_eq_zero.1 (by linear_combination this :
      (B k - σ * (k / rf ((k : κ) + q - 1) q)) * dl (q + k) (fs w q) 0 = 0)).resolve_right (dne _ _)
    linear_combination this
  · have s0 : σ = 0 := by
      rw [b1] at hσ
      have := rne 1 le_rfl
      push_cast at this
      exact (mul_eq_zero.1 hσ.symm).resolve_right (one_div_ne_zero this)
    have H : ∀ n, e n = α * fs w q n + β * d n := fun n => by
      have := hab n; rw [s0] at this; linear_combination this
    have hQ : (q : κ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have u0 := fs_ne hw q 0
    have r := d2 0
    have r' := fs_step hw q 0
    have a0 := H 0
    have a1 := H 1
    rw [e0] at a0
    rw [e1] at a1
    simp only [zero_add, Nat.cast_zero, add_zero] at r r'
    have zq : z + q ≠ 0 := right_ne_zero_of_mul_eq_one (hw q)
    have b0 : β = 0 := by
      have : β * (q * fs w q 0) = 0 := by
        linear_combination (z + q) * (-β * r - α * r' - (z + q) * a1 + z * a0) + β * r'
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hQ u0)
    have α0 : α = 0 := by
      rw [b0] at a0
      exact (mul_eq_zero.1 (by linear_combination -a0 : α * fs w q 0 = 0)).resolve_right u0
    intro n; rw [H, b0, α0]; ring

end Field
end Chain
