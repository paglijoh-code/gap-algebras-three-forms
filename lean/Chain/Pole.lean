import Chain.Ratio
import Chain.Witt
import Chain.Finpoles

/-! # S4: at a pole the row is a model or all entries share the leading term -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset Filter IsLocalRing

section
variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] {q : ℕ} {b : ℕ → K}
  {A : ValuationSubring F}

/-- On a ray with infinitely many top residues, all residues agree. -/
lemma ray_const (hq : 2 ≤ q) (hb0 : b 0 = 0) (hM : ¬ IsModel q b)
    (hA : ∀ c : K, algebraMap K F c ∈ A) {x : ℕ → F}
    (hx : Rel q (fun k => algebraMap K F (b k)) x) {c : F} (hc : c ∉ A)
    (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c)
    (hinf : ∀ N, ∃ n ≥ N, red A (x n / c) ≠ 0) :
    ∃ C ≠ 0, ∀ n, red A (x n / c) = C := by
  have := charZero_residue A hA
  have hy := red_rel (fun k => hA (b k)) hx (not_mem_iff.mp hc) hmax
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
  · refine absurd (witt_ray hq hb0 hA (hx.shift N) hc (fun n => hmax _) (a := N + a) hC fun n => ?_) hM
    have := h (n + N) (by omega)
    push_cast at this
    simpa only [add_assoc] using this

/-- All differences at zero vanish only for the zero sequence. -/
lemma zero_of_dl {κ : Type*} [Field κ] {u : ℕ → κ} (h : ∀ k, dl k u 0 = 0) (n : ℕ) : u n = 0 := by
  have : ∀ n k, dl k u n = 0 := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro k
      have := ih (k + 1)
      rw [dl_succ, ih k] at this
      simpa using this
  exact this n 0

variable (hq : 2 ≤ q) (hb0 : b 0 = 0) (hM : ¬ IsModel q b) (hA : ∀ c : K, algebraMap K F c ∈ A)
include hq hb0 hM hA

/-- After the last top residue there are only finitely many poles. -/
lemma no_right {x : ℤ → F} (hx : Rel q (fun k => algebraMap K F (b k)) x) {h : ℤ}
    (hc : x h ∉ A) (hmax : ∀ n, A.valuation (x n) ≤ A.valuation (x h))
    (hlast : ∀ n > h, red A (x n / x h) = 0) (n : ℤ) (hn : h + q ≤ n) : x n ∈ A := by
  have := charZero_residue A hA
  by_contra hp
  let u : ℕ → F := fun i => x (h + q + i)
  have hu : Rel q (fun k => algebraMap K F (b k)) u := hx.ray (h + q)
  obtain ⟨m, hm, hmm⟩ := max_ray hq (fun k => hA (b k)) hu (p := (n - (h + q)).toNat)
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
        -(algebraMap K F (b k) * (dl (q + k) x h / x h)) / u m := by
      field_simp; linear_combination r
    have z := (red_eq_zero (sub_mem (dum k) (mul_mem (dxm k) (um k)))).mpr (by
      rw [e, v_div_lt m0, Valuation.map_neg]
      exact (mem_iff.mp (mul_mem (hA _) (dxm _))).trans_lt hm1)
    rw [red_sub (dum k) (mul_mem (dxm k) (um k)), red_mul (dxm k) (um k), top, one_mul] at z
    exact (sub_eq_zero.mp z).symm
  have um1 : red A (u m / u m) ≠ 0 := by rw [div_self m0, red_one]; exact one_ne_zero
  by_cases hinf : ∀ N, ∃ n ≥ N, red A (u n / u m) ≠ 0
  · obtain ⟨C, hC, hc⟩ := ray_const hq hb0 hM hA hu hm hmm hinf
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
lemma flat_right {x : ℤ → F} (hx : Rel q (fun k => algebraMap K F (b k)) x) {c : F}
    (hc : c ∉ A) (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c)
    (hinf : ∀ N : ℤ, ∃ n ≥ N, red A (x n / c) ≠ 0) :
    ∃ C ≠ 0, ∀ n, red A (x n / c) = C := by
  have ray : ∀ m : ℤ, ∃ C ≠ 0, ∀ n : ℕ, red A (x (m + n) / c) = C := fun m =>
    ray_const hq hb0 hM hA (hx.ray m) hc (fun n => hmax _) fun N => by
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

end

/-- S4. -/
theorem flat_of_pole {K : Type*} [Field K] [CharZero K] {q : ℕ} {b : ℕ → K}
    {F : Type*} [Field F] [Algebra K F] (hq : 2 ≤ q) (hb : IsChain q b)
    (h : ¬ IsModel q b) (x : ℤ → F) (hx : Rel q (fun k => algebraMap K F (b k)) x)
    (A : ValuationSubring F) (hA : ∀ c : K, algebraMap K F c ∈ A) (hp : ∃ n, x n ∉ A) :
    Flat A x := by
  have := charZero_residue A hA
  have hb0 := hb.zero
  have hbA : ∀ k, algebraMap K F (b k) ∈ A := fun k => hA _
  set x' : ℤ → F := fun i => (-1) ^ (q + 1) * x (-i) with hx'
  have hr : Rel q (fun k => algebraMap K F (b k)) x' := hx.reverse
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
  · exact fin (flat_right hq hb0 h hA hx hm hmax right)
  by_cases left : ∀ N : ℤ, ∃ n ≥ N, red A (x' n / x m) ≠ 0
  · obtain ⟨C, hC, hc⟩ := flat_right hq hb0 h hA hr hm (fun n => by rw [vx']; exact hmax _) left
    refine fin ⟨(red A ((-1) ^ (q + 1)))⁻¹ * C, mul_ne_zero (inv_ne_zero sg0) hC, fun n => ?_⟩
    rw [← hc (-n), rr, neg_neg, inv_mul_cancel_left₀ sg0]
  exfalso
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
  have R := no_right hq hb0 h hA hx (h := t) (by rw [not_mem_iff, vtop t ht]; exact hm1)
    (fun n => by rw [vtop t ht]; exact hmax n)
    (fun n hn => rezero n _ (vtop t ht) (small n (htl n hn)) _ rfl)
  have vs : A.valuation (x' (-s)) = A.valuation (x m) := by rw [vx', neg_neg, vtop s hs]
  have L := no_right hq hb0 h hA hr (h := -s) (by rw [not_mem_iff, vs]; exact hm1)
    (fun n => by rw [vs, vx']; exact hmax _)
    (fun n hn => rezero (-n) _ vs (small _ (hsl _ (by omega))) _ (vx' n))
  have L' : ∀ n, n ≤ s - q → x n ∈ A := fun n hn => by
    have := L (-n) (by omega)
    rwa [mem_iff, vx', neg_neg, ← mem_iff] at this
  have hst : s ≤ t := not_lt.mp fun hlt => ht (hsl t hlt)
  -- P6 for the translate starting at `s`
  let φ := resHom A hA
  obtain ⟨P, Q, hQ, hPQ⟩ := rational_of_finite (q := q) (by omega) (h := fun n => red A (x (n + s) / x m))
    (x := fun n => red A (x (n + s))) (β := fun k => φ (b k)) (L := q) (M := (t - s).toNat)
    (s := (t - s).toNat) (by simpa using hs) (fun n hn => hsl _ (by omega))
    (fun n hn => htl _ (by omega)) (by
      intro n k hn hk hM
      have r := (hx.shift s) n k hk
      have ym : ∀ i, x (i + s) / x m ∈ A := fun i => xm _
      have dm : ∀ k n, dl k (fun i => x (i + s)) n / x m ∈ A := fun k n => by
        rw [← dl_div]; exact mem_iff.mpr (v_dl_le fun i _ => mem_iff.mp (ym _))
      have rd : ∀ k n, dl k (fun i => red A (x (i + s) / x m)) n =
          red A (dl k (fun i => x (i + s)) n / x m) := fun k n => by
        rw [← dl_div, red_dl fun i _ => ym _]
      have i1 : x (n + s) ∈ A := L' _ (by omega)
      have i2 : x (n + (q + k : ℕ) + s) ∈ A := R _ (by push_cast; omega)
      have hb' : φ (b k) = red A (algebraMap K F (b k)) := resHom_apply hA _
      rw [rd, rd, rd, hb', ← red_mul i1 (dm _ _), ← red_mul (dm _ _) i2, ← red_mul (hbA k) (dm _ _),
        ← red_sub (mul_mem i1 (dm _ _)) (mul_mem (dm _ _) i2),
        ← red_add (sub_mem (mul_mem i1 (dm _ _)) (mul_mem (dm _ _) i2)) (mul_mem (hbA k) (dm _ _))]
      rw [show x (n + s) * (dl k (fun i => x (i + s)) (n + q) / x m)
          - dl k (fun i => x (i + s)) n / x m * x (n + (q + k : ℕ) + s)
          + algebraMap K F (b k) * (dl (q + k) (fun i => x (i + s)) n / x m) = 0 by
        field_simp; linear_combination r, red_zero])
  let _ : Algebra K (ResidueField A) := φ.toAlgebra
  exact h (model_of_rational hq hb P Q hQ hPQ)

end Chain
