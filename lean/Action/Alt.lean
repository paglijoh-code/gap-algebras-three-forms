import Action.Fit
import Action.Interval
import Chain.Pole

/-! # At a place with a pole the action is flat or an interval -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter IsLocalRing

section Form
variable {F : Type*} [Field F] [CharZero F] {q : ℕ}

/-- `x` is a density sequence on `ℤ`. -/
def Form (q : ℕ) (x : ℤ → F) : Prop := ∃ t l : F, ∀ n : ℤ, t + n ≠ 0 ∧ x n = X q (t + n) l

/-- No tail of the ray `u` is a density ray. -/
def NF (q : ℕ) (u : ℕ → F) : Prop := ∀ (N : ℕ) (z C : F),
  ¬ ∀ n : ℕ, z + n ≠ 0 ∧ u (n + N) * rf (z + n) q = rf (q : F) q * n + C

lemma form_of_ray (hq : 2 ≤ q) {x : ℤ → F} (hx : Rel q (wittRow F q) x) (m : ℤ) {z C : F}
    (h : ∀ n : ℕ, z + n ≠ 0 ∧ x (m + n) * rf (z + n) q = rf (q : F) q * n + C) : Form q x := by
  have hD := D_ne (K := F) hq
  have hq1 := qsub_ne (K := F) hq
  obtain ⟨t, l, hl, g⟩ := extend_ray hq (hx.ray m) (a := z)
    (l := (C / rf (q : F) q - z) / (q - 1)) (N := 0) fun n _ => ⟨(h n).1, by
      have r0 : rf (z + n) q ≠ 0 := rf_ne_of (fun i => by
        have := (h (n + i)).1; push_cast at this; rwa [← add_assoc] at this) q
      rw [X, eq_div_iff r0, (h n).2]; field_simp; ring⟩
  exact ⟨t - m, l, extend_int hq hx (m := m) hl (by simpa using g)⟩

lemma nf_ray (hq : 2 ≤ q) {x : ℤ → F} (hx : Rel q (wittRow F q) x) (hM : ¬ Form q x) (m : ℤ) :
    NF q (fun i : ℕ => x (m + i)) := fun N z C h => hM <| form_of_ray hq hx (m + N) (z := z) (C := C)
  fun n => ⟨(h n).1, by have := (h n).2; push_cast at this; rwa [add_assoc, add_comm (N : ℤ)]⟩

lemma rf_neg' (z : F) (m : ℕ) : rf (-z) m = (-1) ^ m * rf (z + 1 - m) m := by
  have e : (-1 : F) ^ m = ∏ _i ∈ range m, (-1 : F) := by simp
  rw [rf, rf, ← prod_range_reflect, e, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

lemma form_rev (hq : 2 ≤ q) {x : ℤ → F} (h : Form q (fun i : ℤ => (-1) ^ (q + 1) * x (-i))) :
    Form q x := by
  have hq1 := qsub_ne (K := F) hq
  obtain ⟨t, l, h⟩ := h
  refine ⟨1 - q - t, 1 - l, fun n => ⟨fun h0 => (h (q - 1 - n)).1 ?_, ?_⟩⟩
  · push_cast; linear_combination -h0
  · have e := (h (-n)).2
    simp only [neg_neg] at e
    have s : ((-1 : F) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    have s0 : (-1 : F) ^ q ≠ 0 := pow_ne_zero _ (by simp)
    have r := rf_neg' (-(t + ((-n : ℤ) : F))) q
    rw [neg_neg, show -(t + ((-n : ℤ) : F)) + 1 - q = 1 - q - t + n by push_cast; ring] at r
    rw [X, r] at e
    have r0 : rf (1 - q - t + n : F) q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at r
      rw [rf, prod_eq_zero_iff] at r
      obtain ⟨i, _, hi⟩ := r
      exact (h (-n + i)).1 (by push_cast at hi ⊢; linear_combination hi)
    rw [X, eq_div_iff r0]
    rw [eq_div_iff (mul_ne_zero s0 r0)] at e
    push_cast at e
    linear_combination -e - x n * rf (1 - q - t + n : F) q * s

/-- A finitely supported sequence whose high differences vanish is zero. -/
lemma supp_zero {w : ℕ → F} {N K : ℕ} (hN : ∀ n, N ≤ n → w n = 0) (hK : ∀ k, K ≤ k → dl k w 0 = 0)
    (m : ℕ) : w m = 0 := by
  have ep : EP fun k => dl k w 0 := by
    have : (fun k => dl k w 0) = fun k => ∑ i ∈ range N, (-1) ^ i * w i * (k.choose i : F) := by
      funext k
      rw [dl_eq_sum]
      have e1 : ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : F) * w (0 + (i : ℕ))
          = ∑ i ∈ range (k + 1 + N), (-1) ^ i * w i * (k.choose i : F) := by
        rw [← sum_subset (range_mono (Nat.le_add_right (k + 1) N)) fun i _ hi => by
          rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp]
        exact sum_congr rfl fun i _ => by rw [zero_add]; ring
      refine Eq.trans e1 ?_
      exact (sum_subset (range_mono (Nat.le_add_left N (k + 1))) fun i _ hi => by
        rw [hN i (by simpa using hi)]; simp).symm
    rw [this]
    exact EP.sum _ fun i _ => (EP.const _).mul (EP.choose i)
  exact zero_of_dl (ep.ext (EP.const 0) (Eventually.frequently (eventually_atTop.mpr ⟨K, hK⟩))) m

/-- A finitely supported commuting sequence on `ℤ` has support of width less than `q`. -/
lemma block_int {y : ℤ → F} (hy : Rel q 0 y) {f g : ℤ} (hf : y f ≠ 0) (hg : y g ≠ 0)
    (hpos : ∀ n > g, y n = 0) : g < f + q := by
  by_contra hlt
  have := supp_zero (w := fun i : ℕ => y (f + q + i)) (N := (g - f - q + 1).toNat)
    (K := (g - f - q + 1).toNat) (fun n hn => hpos _ (by omega)) (fun k hk => by
      have r := hy f k (by omega)
      rw [hpos (f + (q + k : ℕ)) (by push_cast; omega)] at r
      rw [dl_natCast]
      simpa [hf] using r) (g - f - q).toNat
  rw [show f + q + ((g - f - q).toNat : ℤ) = g by omega] at this
  exact hg this

end Form

section Ray
variable {K F : Type*} [Field K] [CharZero K] [Field F] [IsAlgClosed F] [Algebra K F] [CharZero F]
  {q : ℕ} {A : ValuationSubring F}

/-- On a ray with infinitely many top residues, all residues agree. -/
lemma ray_const (hq : 2 ≤ q)     (hA : ∀ c : K, algebraMap K F c ∈ A) {x : ℕ → F}
    (hx : Rel q (wittRow F q) x) {c : F} (hc : c ∉ A)
    (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c)
    (hM : NF q x) (hinf : ∀ N, ∃ n ≥ N, red A (x n / c) ≠ 0) :
    ∃ C ≠ 0, ∀ n, red A (x n / c) = C := by
  have := charZero_residue A hA
  have hy := red_rel (witt_memA (K := K) hA) hx (not_mem_iff.mp hc) hmax
  obtain ⟨N, ⟨C, hC, h⟩ | ⟨a, C, hC, h⟩⟩ := commuting_ray hq _ hy hinf
  · refine ⟨C, hC, fun n => ?_⟩
    have down : ∀ j, ∀ n, N ≤ n + j → red A (x n / c) = C := by
      intro j
      induction j with
      | zero => exact fun n hn => h n hn
      | succ j ih =>
        intro n hn
        have r := hy n 1 le_rfl
        simp only [dl_one, Nat.cast_id, Pi.zero_apply, zero_mul, add_zero] at r
        rw [ih (n + 1) (by omega), ih (n + q) (by omega), ih (n + q + 1) (by omega),
          ih (n + (q + 1)) (by omega)] at r
        have : (red A (x n / c) - C) * C = 0 := by linear_combination -r
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hC)
    exact down N n (by omega)
  · obtain ⟨z, C', h'⟩ := fit hq hA (hx.shift N) hc (fun n => hmax _) (a := N + a) hC fun n => by
      have := h (n + N) (by omega)
      push_cast at this
      rwa [add_assoc, add_comm (n : ResidueField A)] at this
    exact absurd h' (hM N z C')

variable (hq : 2 ≤ q) (hA : ∀ c : K, algebraMap K F c ∈ A)
include hq hA

/-- After the last top residue there are only finitely many poles. -/
lemma no_right {x : ℤ → F} (hM : ¬ Form q x) (hx : Rel q (wittRow F q) x) {h : ℤ}
    (hc : x h ∉ A) (hmax : ∀ n, A.valuation (x n) ≤ A.valuation (x h))
    (hlast : ∀ n > h, red A (x n / x h) = 0) (n : ℤ) (hn : h + q ≤ n) : x n ∈ A := by
  have := charZero_residue A hA
  by_contra hp
  let u : ℕ → F := fun i => x (h + q + i)
  have hu : Rel q (wittRow F q) u := hx.ray (h + q)
  obtain ⟨m, hm, hmm⟩ := max_ray hq (witt_memA (K := K) hA) hu (p := (n - (h + q)).toNat)
    (by simpa only [u, show h + q + ((n - (h + q)).toNat : ℤ) = n by omega] using hp)
  have hc1 := not_mem_iff.mp hc
  have hm1 := not_mem_iff.mp hm
  have c0 : x h ≠ 0 := by intro h0; rw [h0] at hc; exact hc (zero_mem A)
  have m0 : u m ≠ 0 := by intro h0; rw [h0] at hm; exact hm (zero_mem A)
  have xm : ∀ i, x i / x h ∈ A := fun i => mem_iff.mpr (v_div_le c0 (hmax i))
  have um : ∀ i, u i / u m ∈ A := fun i => mem_iff.mpr (v_div_le m0 (hmm i))
  have xh : red A (x h / x h) = 1 := by rw [div_self c0, red_one]
  -- the differences of the residue of `x` at `h`
  have top : ∀ k, red A (dl k x h / x h) = 1 := by
    intro k
    rw [← dl_div, red_dl fun i _ => xm _, dl_eq_sum, sum_eq_single 0]
    · simpa using xh
    · intro i _ hi; rw [hlast _ (by omega), mul_zero]
    · simp
  have dxm : ∀ k, dl k x h / x h ∈ A := fun k => by
    rw [← dl_div]; exact mem_iff.mpr (v_dl_le fun i _ => mem_iff.mp (xm _))
  have dum : ∀ k, dl k u 0 / u m ∈ A := fun k => by
    rw [← dl_div]; exact dl_mem um k 0
  have key : ∀ k, 1 ≤ k → red A (u k / u m) = dl k (fun i => red A (u i / u m)) 0 := by
    intro k hk
    have r := hx h k hk
    have e1 : dl k x (h + q) = dl k u 0 := by simp only [u]; rw [dl_natCast]; simp
    have e2 : x (h + (q + k : ℕ)) = u k := by simp only [u]; congr 1; push_cast; ring
    rw [e1, e2] at r
    rw [← red_dl' um, dl_div]
    have e : dl k u 0 / u m - dl k x h / x h * (u k / u m) =
        -(wittRow F q k * (dl (q + k) x h / x h)) / u m := by
      field_simp; linear_combination r
    have z := (red_eq_zero (sub_mem (dum k) (mul_mem (dxm k) (um k)))).mpr (by
      rw [e, v_div_lt m0, Valuation.map_neg]
      exact (mem_iff.mp (mul_mem (witt_memA (K := K) hA _) (dxm _))).trans_lt hm1)
    rw [red_sub (dum k) (mul_mem (dxm k) (um k)), red_mul (dxm k) (um k), top, one_mul] at z
    exact (sub_eq_zero.mp z).symm
  have um1 : red A (u m / u m) ≠ 0 := by rw [div_self m0, red_one]; exact one_ne_zero
  by_cases hinf : ∀ N, ∃ n ≥ N, red A (u n / u m) ≠ 0
  · obtain ⟨C, hC, hc⟩ := ray_const hq hA hu hm hmm (nf_ray hq hx hM _) hinf
    have := key 1 le_rfl
    rw [dl_one, hc, hc, hc, sub_self] at this
    exact hC this
  · push Not at hinf
    obtain ⟨N, hN⟩ := hinf
    set w : ℕ → ResidueField A := fun i => red A (u i / u m) with hw
    have ep : EP fun k => dl k w 0 := by
      have : (fun k => dl k w 0) = fun k => ∑ i ∈ range N, (-1) ^ i * w i * (k.choose i : ResidueField A) := by
        funext k
        rw [dl_eq_sum]
        have e1 : ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : ResidueField A) * w (0 + (i : ℕ))
            = ∑ i ∈ range (k + 1 + N), (-1) ^ i * w i * (k.choose i : ResidueField A) := by
          rw [← sum_subset (range_mono (Nat.le_add_right (k + 1) N)) fun i _ hi => by
            rw [Nat.choose_eq_zero_of_lt (by simpa using hi)]; simp]
          exact sum_congr rfl fun i _ => by rw [zero_add]; ring
        refine Eq.trans e1 ?_
        exact (sum_subset (range_mono (Nat.le_add_left N (k + 1))) fun i _ hi => by
          rw [hw]; dsimp only; rw [hN i (by simpa using hi)]; simp).symm
      rw [this]
      exact EP.sum _ fun i _ => (EP.const _).mul (EP.choose i)
    have all := ep.ext (EP.const 0) (Eventually.frequently (eventually_atTop.mpr
      ⟨N + 1, fun k hk => by rw [← key k (by omega)]; exact hN k (by omega)⟩))
    exact um1 (zero_of_dl all m)

/-- If there are infinitely many top residues to the right, the sequence is flat. -/
lemma flat_right {x : ℤ → F} (hM : ¬ Form q x) (hx : Rel q (wittRow F q) x) {c : F}
    (hc : c ∉ A) (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c)
    (hinf : ∀ N : ℤ, ∃ n ≥ N, red A (x n / c) ≠ 0) :
    ∃ C ≠ 0, ∀ n, red A (x n / c) = C := by
  have ray : ∀ m : ℤ, ∃ C ≠ 0, ∀ n : ℕ, red A (x (m + n) / c) = C := fun m =>
    ray_const hq hA (hx.ray m) hc (fun n => hmax _) (nf_ray hq hx hM _) fun N => by
      obtain ⟨n, h1, h2⟩ := hinf (m + N)
      exact ⟨(n - m).toNat, by omega, by rwa [show m + ((n - m).toNat : ℤ) = n by omega]⟩
  obtain ⟨C, hC, h0⟩ := ray 0
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨C', _, h1⟩ := ray (min n 0)
  have a := h1 (n - min n 0).toNat
  have b := h1 (0 - min n 0).toNat
  have c := h0 0
  rw [show min n 0 + ((n - min n 0).toNat : ℤ) = n by omega] at a
  rw [show min n 0 + ((0 - min n 0).toNat : ℤ) = 0 by omega] at b
  simp only [Nat.cast_zero, add_zero] at c
  rw [a, ← b, c]

/-- The residues to the right of an interval place. -/
lemma int_right {x : ℤ → F} (hx : Rel q (wittRow F q) x) {c : F} (hc : c ∉ A)
    (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c) {f g : ℤ} (hf : red A (x f / c) ≠ 0)
    (hg : red A (x g / c) ≠ 0) (hneg : ∀ n < f, red A (x n / c) = 0)
    (hpos : ∀ n > g, red A (x n / c) = 0) (hfg : g < f + q)
    (R : ∀ n, g + q ≤ n → x n ∈ A) (L : ∀ n, n ≤ f - q → x n ∈ A) :
    ∃ C, ∀ n, f + 3 * q ≤ n → x n ∈ A ∧ red A (x n) * rf ((n : ResidueField A) + (1 - q - f)) q =
      rf (q : ResidueField A) q * n + C := by
  have := charZero_residue A hA
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem A)
  have hgf : f ≤ g := not_lt.mp fun hlt => hg (hneg g hlt)
  have ym : ∀ i, x i / c ∈ A := fun i => mem_iff.mpr (v_div_le hc0 (hmax i))
  have hbA := witt_memA (q := q) hA
  have rb : ∀ k, red A (wittRow F q k) = wittRow (ResidueField A) q k := fun k => by
    rw [← witt_map (K := K), ← resHom_apply hA]
    simp [wittRow, map_div₀, map_mul, map_rf (resHom A hA)]
  obtain ⟨C, hC⟩ := interval_form (q := q) (by omega) (h := fun n => red A (x (n + f) / c))
    (y := fun n => red A (x (n + f))) (L := q) (M := (g - f).toNat)
    (s := (g - f).toNat) (by simpa using hf) (fun n hn => hneg _ (by omega))
    (fun n hn => hpos _ (by omega)) (by
      intro n k hn hk hM
      have r := (hx.shift f) n k hk
      have ym : ∀ i, x (i + f) / c ∈ A := fun i => ym _
      have dm : ∀ k n, dl k (fun i => x (i + f)) n / c ∈ A := fun k n => by
        rw [← dl_div]; exact mem_iff.mpr (v_dl_le fun i _ => mem_iff.mp (ym _))
      have rd : ∀ k n, dl k (fun i => red A (x (i + f) / c)) n =
          red A (dl k (fun i => x (i + f)) n / c) := fun k n => by
        rw [← dl_div, red_dl fun i _ => ym _]
      have i1 : x (n + f) ∈ A := L _ (by omega)
      have i2 : x (n + (q + k : ℕ) + f) ∈ A := R _ (by push_cast; omega)
      rw [rd, rd, rd, ← rb, ← red_mul i1 (dm _ _), ← red_mul (dm _ _) i2, ← red_mul (hbA k) (dm _ _),
        ← red_sub (mul_mem i1 (dm _ _)) (mul_mem (dm _ _) i2),
        ← red_add (sub_mem (mul_mem i1 (dm _ _)) (mul_mem (dm _ _) i2)) (mul_mem (hbA k) (dm _ _))]
      rw [show x (n + f) * (dl k (fun i => x (i + f)) (n + q) / c)
          - dl k (fun i => x (i + f)) n / c * x (n + (q + k : ℕ) + f)
          + wittRow F q k * (dl (q + k) (fun i => x (i + f)) n / c) = 0 by
        field_simp; linear_combination r, red_zero])
  refine ⟨C - rf (q : ResidueField A) q * f, fun n hn => ⟨R n (by omega), ?_⟩⟩
  have := hC (n - f).toNat (by omega)
  have e : (((n - f).toNat : ℕ) : ℤ) = n - f := by omega
  have e' : (((n - f).toNat : ℕ) : ResidueField A) = n - f := by
    rw [← Int.cast_natCast (R := ResidueField A), e]; push_cast; ring
  rw [e, e', sub_add_cancel] at this
  rw [show (n : ResidueField A) + (1 - q - f) = n - f + 1 - q by ring, this]; ring

/-- **Two alternatives.** At a place with a pole, `x` is flat, or its poles lie in a short
interval and the far residues are density sequences with integral parameters. -/
theorem alt {x : ℤ → F} (h : ¬ Form q x) (hx : Rel q (wittRow F q) x) (hp : ∃ n, x n ∉ A) :
    Flat A x ∨ ∃ f g : ℤ, x f ∉ A ∧ f ≤ g ∧ g < f + q ∧
      (∃ C, ∀ n, f + 3 * q ≤ n → x n ∈ A ∧
        red A (x n) * rf ((n : ResidueField A) + (1 - q - f)) q = rf (q : ResidueField A) q * n + C) ∧
      (∃ C, ∀ n, n ≤ g - 3 * q → x n ∈ A ∧
        red A (x n) * rf ((n : ResidueField A) + -g) q = rf (q : ResidueField A) q * n + C) := by
  have := charZero_residue A hA
  have hbA := witt_memA (q := q) hA
  set x' : ℤ → F := fun i => (-1) ^ (q + 1) * x (-i) with hx'
  have hr : Rel q (wittRow F q) x' := hx.reverse
  have h' : ¬ Form q x' := fun g => h (form_rev hq g)
  have sgn : A.valuation ((-1 : F) ^ (q + 1)) = 1 := by rw [map_pow, Valuation.map_neg, map_one, one_pow]
  have vx' : ∀ n, A.valuation (x' n) = A.valuation (x (-n)) := fun n => by
    simp only [hx']; rw [map_mul, sgn, one_mul]
  -- a global maximum
  obtain ⟨p, hp⟩ := hp
  obtain ⟨m, hm, hmax⟩ : ∃ m, x m ∉ A ∧ ∀ n, A.valuation (x n) ≤ A.valuation (x m) := by
    obtain ⟨m1, h1, h2⟩ := max_ray hq hbA (hx.ray p) (p := 0) (by simpa using hp)
    obtain ⟨m2, h3, h4⟩ := max_ray hq hbA (hr.ray (-p)) (p := 0) (by
      rw [not_mem_iff, vx']; simpa using not_mem_iff.mp hp)
    simp only [not_mem_iff, vx'] at h1 h3 h4
    have r : ∀ n, p ≤ n → A.valuation (x n) ≤ A.valuation (x (p + m1)) := fun n hn => by
      simpa only [show p + ((n - p).toNat : ℤ) = n by omega] using h2 (n - p).toNat
    have l : ∀ n, n ≤ p → A.valuation (x n) ≤ A.valuation (x (-(-p + m2))) := fun n hn => by
      simpa only [show -(-p + ((p - n).toNat : ℤ)) = n by omega] using h4 (p - n).toNat
    rcases le_total (A.valuation (x (p + m1))) (A.valuation (x (-(-p + m2)))) with g | g
    · exact ⟨_, not_mem_iff.mpr h3, fun n => (le_total p n).elim (fun a => (r n a).trans g) (l n)⟩
    · exact ⟨_, not_mem_iff.mpr h1, fun n => (le_total p n).elim (r n) (fun a => (l n a).trans g)⟩
  have hm1 := not_mem_iff.mp hm
  have m0 : x m ≠ 0 := by intro h0; rw [h0] at hm; exact hm (zero_mem A)
  have xm : ∀ i, x i / x m ∈ A := fun i => mem_iff.mpr (v_div_le m0 (hmax i))
  have xm1 : red A (x m / x m) ≠ 0 := by rw [div_self m0, red_one]; exact one_ne_zero
  have fin : (∃ C ≠ 0, ∀ n, red A (x n / x m) = C) → Flat A x := by
    rintro ⟨C, hC, hc⟩
    have v0 : ∀ n, A.valuation (x n) = A.valuation (x m) := fun n => by
      refine le_antisymm (hmax n) (not_lt.mp fun hlt => hC ?_)
      rw [← hc n]; exact (red_eq_zero (xm n)).mpr ((v_div_lt m0).mpr hlt)
    have x0 : x 0 ≠ 0 := (map_ne_zero A.valuation).mp (by rw [v0]; exact (map_ne_zero _).mpr m0)
    refine ⟨by rw [not_mem_iff, v0]; exact hm1, fun n => ?_⟩
    rw [show x n / x 0 - 1 = (x n - x 0) / x 0 by field_simp, v_div_lt x0, v0 0, ← v_div_lt m0,
      sub_div, ← red_eq_zero (sub_mem (xm _) (xm _)), red_sub (xm _) (xm _), hc, hc, sub_self]
  have rr : ∀ n, red A (x' n / x m) = red A ((-1) ^ (q + 1)) * red A (x (-n) / x m) := fun n => by
    have s : (-1 : F) ^ (q + 1) ∈ A := mem_iff.mpr sgn.le
    rw [← red_mul s (xm _)]; simp only [hx']; rw [mul_div_assoc]
  have sg0 : red A ((-1 : F) ^ (q + 1)) ≠ 0 := fun h0 => by
    have := (red_eq_zero (mem_iff.mpr sgn.le)).mp h0
    exact absurd sgn this.ne
  by_cases right : ∀ N : ℤ, ∃ n ≥ N, red A (x n / x m) ≠ 0
  · exact .inl <| fin (flat_right hq hA h hx hm hmax right)
  by_cases left : ∀ N : ℤ, ∃ n ≥ N, red A (x' n / x m) ≠ 0
  · obtain ⟨C, hC, hc⟩ := flat_right hq hA h' hr hm (fun n => by rw [vx']; exact hmax _) left
    refine .inl <| fin ⟨(red A ((-1) ^ (q + 1)))⁻¹ * C, mul_ne_zero (inv_ne_zero sg0) hC, fun n => ?_⟩
    rw [← hc (-n), rr, neg_neg, inv_mul_cancel_left₀ sg0]
  right
  push Not at right left
  obtain ⟨N1, h1⟩ := right
  obtain ⟨N2, h2⟩ := left
  have h2' : ∀ n, n ≤ -N2 → red A (x n / x m) = 0 := fun n hn => by
    have := h2 (-n) (by omega)
    rw [rr, neg_neg] at this
    exact (mul_eq_zero.mp this).resolve_left sg0
  -- last and first top residues
  obtain ⟨t, ht, htl⟩ : ∃ t, red A (x t / x m) ≠ 0 ∧ ∀ n > t, red A (x n / x m) = 0 := by
    obtain ⟨t, a, c⟩ := Int.exists_greatest_of_bdd (P := fun n => red A (x n / x m) ≠ 0)
      ⟨N1, fun z hz => not_lt.mp fun hlt => hz (h1 z hlt.le)⟩ ⟨m, xm1⟩
    exact ⟨t, a, fun n hn => by_contra fun hne => absurd (c n hne) (by omega)⟩
  obtain ⟨s, hs, hsl⟩ : ∃ s, red A (x s / x m) ≠ 0 ∧ ∀ n < s, red A (x n / x m) = 0 := by
    obtain ⟨t, a, c⟩ := Int.exists_least_of_bdd (P := fun n => red A (x n / x m) ≠ 0)
      ⟨-N2, fun z hz => not_lt.mp fun hlt => hz (h2' z hlt.le)⟩ ⟨m, xm1⟩
    exact ⟨t, a, fun n hn => by_contra fun hne => absurd (c n hne) (by omega)⟩
  have vtop : ∀ n, red A (x n / x m) ≠ 0 → A.valuation (x n) = A.valuation (x m) := fun n hn =>
    le_antisymm (hmax n) (not_lt.mp fun hlt => hn ((red_eq_zero (xm n)).mpr ((v_div_lt m0).mpr hlt)))
  have rezero : ∀ n c, A.valuation c = A.valuation (x m) → A.valuation (x n) < A.valuation (x m) →
      ∀ y, A.valuation y = A.valuation (x n) → red A (y / c) = 0 := fun n c hc hn y hy => by
    have c0 : c ≠ 0 := (map_ne_zero A.valuation).mp (by rw [hc]; exact (map_ne_zero _).mpr m0)
    exact (red_eq_zero (mem_iff.mpr (v_div_le c0 (by rw [hy, hc]; exact hn.le)))).mpr
      ((v_div_lt c0).mpr (by rw [hy, hc]; exact hn))
  have small : ∀ n, red A (x n / x m) = 0 → A.valuation (x n) < A.valuation (x m) := fun n hn =>
    (v_div_lt m0).mp ((red_eq_zero (xm n)).mp hn)
  have R := no_right hq hA h hx (h := t) (by rw [not_mem_iff, vtop t ht]; exact hm1)
    (fun n => by rw [vtop t ht]; exact hmax n)
    (fun n hn => rezero n _ (vtop t ht) (small n (htl n hn)) _ rfl)
  have vs : A.valuation (x' (-s)) = A.valuation (x m) := by rw [vx', neg_neg, vtop s hs]
  have L := no_right hq hA h' hr (h := -s) (by rw [not_mem_iff, vs]; exact hm1)
    (fun n => by rw [vs, vx']; exact hmax _)
    (fun n hn => rezero (-n) _ vs (small _ (hsl _ (by omega))) _ (vx' n))
  have L' : ∀ n, n ≤ s - q → x n ∈ A := fun n hn => by
    have := L (-n) (by omega)
    rwa [mem_iff, vx', neg_neg, ← mem_iff] at this
  have hst : s ≤ t := not_lt.mp fun hlt => ht (hsl t hlt)
  have bl := block_int (red_rel hbA hx hm1 hmax) hs ht htl
  refine ⟨s, t, by rw [not_mem_iff, vtop s hs]; exact hm1, hst, bl,
    int_right hq hA hx hm hmax hs ht hsl htl bl R L', ?_⟩
  obtain ⟨C, hC⟩ := int_right hq hA hr hm (fun n => by rw [vx']; exact hmax _) (f := -t) (g := -s)
    (by rw [rr, neg_neg]; exact mul_ne_zero sg0 ht) (by rw [rr, neg_neg]; exact mul_ne_zero sg0 hs)
    (fun n hn => by rw [rr, htl _ (by omega), mul_zero])
    (fun n hn => by rw [rr, hsl _ (by omega), mul_zero]) (by omega) L
    (fun n hn => by
      have := R (-n) (by omega)
      rwa [mem_iff, vx', ← mem_iff])
  refine ⟨-C, fun n hn => ?_⟩
  obtain ⟨c1, c2⟩ := hC (-n) (by omega)
  have mx : x n ∈ A := by rwa [mem_iff, vx', neg_neg, ← mem_iff] at c1
  refine ⟨mx, ?_⟩
  have sA : (-1 : F) ^ (q + 1) ∈ A := mem_iff.mpr sgn.le
  have one : red A ((-1 : F) ^ (q + 1)) = (-1) ^ (q + 1) := by
    have : ∀ m : ℕ, (-1 : F) ^ m ∈ A ∧ red A ((-1 : F) ^ m) = (-1) ^ m := by
      intro m
      have n1 : (-1 : F) ∈ A := neg_mem (one_mem A)
      have r1 : red A (-1 : F) = -1 := by
        have := red_sub (zero_mem A) (one_mem A); simpa [red_zero, red_one] using this
      induction m with
      | zero => exact ⟨by simp [one_mem], by simp [red_one]⟩
      | succ m ih => rw [pow_succ, pow_succ]; exact ⟨mul_mem ih.1 n1, by rw [red_mul ih.1 n1, ih.2, r1]⟩
    exact (this _).2
  simp only [hx', neg_neg] at c2
  rw [red_mul sA mx, one, show (((-n : ℤ) : ResidueField A) + (1 - q - ((-t : ℤ) : ResidueField A))) =
    -((n : ResidueField A) - t + q - 1) by push_cast; ring, rf_neg',
    show (n : ResidueField A) - t + q - 1 + 1 - q = n + -t by ring] at c2
  have s2 : ((-1 : ResidueField A) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  push_cast at c2
  linear_combination -c2 - red A (x n) * rf ((n : ResidueField A) + -t) q * s2

end Ray
end Action
