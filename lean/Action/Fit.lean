import Action.Extend
import Action.Finite
import Chain.Witt

/-! # Fitting: a ray with hypergeometric top residues is a density ray -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset IsLocalRing Polynomial

section Val
variable {F : Type*} [Field F] {A : ValuationSubring F}

lemma err_bound' {b u e : ℕ → F} {C' : F} {g : A.ValueGroup} [CharZero F] (hq : 1 ≤ q) (hbA : ∀ k, b k ∈ A) (hu : ∀ n, u n ∈ A)
    (hC : 1 < A.valuation C')
    (h2 : ∀ n, A.valuation (2 * u n - u (n + 1)) = 1)
    (he : ∀ n, A.valuation (e n) < A.valuation C')
    (h : ∀ n, C' * LL q 1 u e n + BB q 1 e e n +
      b 1 * dl (q + 1) e n = 0)
    (h0 : ∀ i ≤ q, A.valuation (e i) ≤ g) (n : ℕ) :
    A.valuation (e n) ≤ g := by
  induction n using Nat.strong_induction_on with
  | _ N ih =>
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, rfl⟩ : ∃ n, N = n + q + 1 := ⟨N - q - 1, by
      have : ¬ N ≤ q := fun hN => absurd (h0 N hN) (not_le.mpr hlt)
      omega⟩
    have hn := h n
    set v := A.valuation with hv
    set E := e (n + q + 1) with hE
    have uv : ∀ n, v (u n) ≤ 1 := fun n => mem_iff.mp (hu n)
    have C0 : 0 < v C' := zero_lt_one.trans hC
    have E0 : 0 < v E := zero_le.trans_lt hlt
    have gg : v (C' * (2 * u n - u (n + 1)) * E) = v C' * v E := by rw [map_mul, map_mul, h2, mul_one]
    have eq : C' * (2 * u n - u (n + 1)) * E =
        C' * (u n * e (n + q)) + C' * (e n * (u (n + q) - u (n + q + 1))) +
        C' * ((e (n + 1) - e n) * u (n + q + 1)) + e n * (e (n + q) - E) + (e (n + 1) - e n) * E +
        b 1 * dl (q + 1) e n := by
      simp only [LL, BB, dl_one, ← add_assoc] at hn
      linear_combination -hn
    have big : ∀ t : F, v t ≤ g → v (C' * t) < v C' * v E := fun t ht => by
      rw [map_mul]; exact mul_lt_mul_of_pos_left (ht.trans_lt hlt) C0
    have m1 : ∀ s' t : F, v s' ≤ 1 → v t ≤ g → v (s' * t) ≤ g := fun s' t a b => by
      rw [map_mul]; exact (mul_le_mul' a b).trans (one_mul _).le
    have sb : ∀ s' t : F, ∀ g', v s' ≤ g' → v t ≤ g' → v (s' - t) ≤ g' := fun s' t g' a b =>
      (A.valuation.map_sub _ _).trans (max_le a b)
    have en := ih n (by omega)
    have enq := ih (n + q) (by omega)
    have d1 : v (e (n + 1) - e n) ≤ g := sb _ _ _ (ih (n + 1) (by omega)) en
    have d2 : v (e (n + 1) - e n) < v C' := (A.valuation.map_sub _ _).trans_lt (max_lt (he _) (he _))
    have : v (C' * (2 * u n - u (n + 1)) * E) < v C' * v E := by
      rw [eq]
      have ad : ∀ s' t : F, v s' < v C' * v E → v t < v C' * v E → v (s' + t) < v C' * v E :=
        fun s' t a b => (A.valuation.map_add _ _).trans_lt (max_lt a b)
      refine ad _ _ (ad _ _ (ad _ _ (ad _ _ (ad _ _ ?_ ?_) ?_) ?_) ?_) ?_
      · exact big _ (m1 _ _ (uv _) enq)
      · refine big _ ?_
        rw [mul_comm]; exact m1 _ _ (sb _ _ _ (uv _) (uv _)) en
      · refine big _ ?_
        rw [mul_comm]; exact m1 _ _ (uv _) d1
      · rw [map_mul]
        refine (mul_le_mul_right (sb _ _ (v E) (enq.trans hlt.le) le_rfl) _).trans_lt ?_
        exact mul_lt_mul_of_pos_right (he n) E0
      · rw [map_mul]; exact mul_lt_mul_of_pos_right d2 E0
      · rw [map_mul]
        have : v (dl (q + 1) e n) ≤ v E := v_dl_le fun i hi => by
          rcases eq_or_lt_of_le hi with rfl | hi
          · exact le_rfl
          · exact (ih (n + i) (by omega)).trans hlt.le
        refine (mul_le_mul' (mem_iff.mp (hbA 1)) this).trans_lt ?_
        exact mul_lt_mul_of_pos_right hC E0
    exact absurd gg this.ne

lemma red_rf {z : F} (hz : z ∈ A) (m : ℕ) : rf z m ∈ A ∧ red A (rf z m) = rf (red A z) m := by
  induction m with
  | zero => exact ⟨by simp [rf, one_mem], by simp [rf, red_one]⟩
  | succ m ih =>
    have h := add_mem hz (natCast_mem A m)
    rw [rf_succ, rf_succ]
    exact ⟨mul_mem ih.1 h, by rw [red_mul ih.1 h, ih.2, red_add hz (natCast_mem A m), red_natCast]⟩

/-- A monic polynomial that is small at an integral point has a root near it. -/
lemma root_near [IsAlgClosed F] {P : F[X]} (hP : P.Monic) {β : F}
    (h : A.valuation (P.eval β) < 1) : ∃ z, P.eval z = 0 ∧ A.valuation (β - z) < 1 := by
  by_contra hne
  push Not at hne
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP, map_multiset_prod] at h
  refine absurd h (not_lt.mpr (Multiset.one_le_prod_of_one_le ?_))
  intro g hg
  simp only [Multiset.mem_map, exists_exists_and_eq_and] at hg
  obtain ⟨z, hz, rfl⟩ := hg
  exact hne z (isRoot_of_mem_roots hz)

end Val

section Fit
variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Algebra K F] {q : ℕ}
  {A : ValuationSubring F}

lemma witt_map (k : ℕ) : algebraMap K F (wittRow K q k) = wittRow F q k := by
  simp [wittRow, map_div₀, map_mul, map_rf (algebraMap K F)]

lemma witt_memA (hA : ∀ c : K, algebraMap K F c ∈ A) (k : ℕ) : wittRow F q k ∈ A :=
  witt_map (K := K) (F := F) (q := q) k ▸ hA _

/-- **Step 3.** -/
theorem fit [IsAlgClosed F] (hq : 2 ≤ q) (hA : ∀ c : K, algebraMap K F c ∈ A) {x : ℕ → F}
    (hx : Rel q (wittRow F q) x) {c : F} (hc : c ∉ A)
    (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c) {a C : ResidueField A} (hC : C ≠ 0)
    (hH : ∀ n : ℕ, a + n ≠ 0 ∧ red A (x n / c) * rf (a + n) q = C) :
    ∃ z C' : F, ∀ n : ℕ, z + n ≠ 0 ∧ x n * rf (z + n) q = rf (q : F) q * n + C' := by
  have := charZero_residue A hA
  have hc1 := not_mem_iff.mp hc
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem A)
  have hqk : (q : ResidueField A) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have na : ∀ n : ℕ, a + n ≠ 0 := fun n => (hH n).1
  set y : ℕ → ResidueField A := fun n => red A (x n / c) with hy
  have xm : ∀ n, x n / c ∈ A := fun n => mem_iff.mpr (v_div_le hc0 (hmax n))
  let wb : ℕ → ResidueField A := fun n => (a + n)⁻¹
  have hwb : ∀ n : ℕ, wb n * (a + n) = 1 := fun n => inv_mul_cancel₀ (na n)
  have yf : ∀ n, y n = C * fs wb q n := fun n => by
    have h1 := (hH n).2
    have h2 := rf_mul_fs hwb q n
    rw [add_comm (n : ResidueField A)] at h2
    linear_combination fs wb q n * h1 - y n * h2
  have ub0 := fs_ne hwb q
  have ybs := fs_step hwb q 0
  simp only [Nat.cast_zero, add_zero, zero_add] at ybs
  have hd : red A ((x 0 - x 1) / c) = y 0 - y 1 := by rw [sub_div, red_sub (xm 0) (xm 1)]
  have hy01 : (y 0 - y 1) * a = q * y 1 := by rw [yf, yf]; linear_combination -C * ybs
  have hyd : y 0 - y 1 ≠ 0 := by
    have : (y 0 - y 1) * (a + q) = q * y 0 := by rw [yf, yf]; linear_combination -C * ybs
    exact left_ne_zero_of_mul (this ▸ mul_ne_zero hqk (by rw [yf]; exact mul_ne_zero hC (ub0 0)))
  have hdF : x 0 - x 1 ≠ 0 := by
    intro h; rw [h, zero_div, red_zero] at hd; exact hyd hd.symm
  have unit_v : ∀ t : F, t ∈ A → red A t ≠ 0 → A.valuation t = 1 := fun t ht h =>
    le_antisymm (mem_iff.mp ht) (not_lt.mp fun h' => h ((red_eq_zero ht).mpr h'))
  have unit_inv : ∀ t : F, t ∈ A → red A t ≠ 0 → t⁻¹ ∈ A ∧ red A t⁻¹ = (red A t)⁻¹ := by
    intro t ht h
    have t0 : t ≠ 0 := by rintro rfl; exact h red_zero
    have m : t⁻¹ ∈ A := mem_iff.mpr (by rw [map_inv₀, unit_v t ht h, inv_one])
    refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← red_mul m ht, inv_mul_cancel₀ t0, red_one]
  have qm := natCast_mem A
  set D : F := rf (q : F) q with hD
  have DA : D ∈ A := (red_rf (qm q) q).1
  obtain ⟨β, hβd, hβA, hβa⟩ : ∃ β : F, (x 0 - x 1) * β = q * x 1 ∧ β ∈ A ∧ red A β = a := by
    have dm : (x 0 - x 1) / c ∈ A := by rw [sub_div]; exact sub_mem (xm 0) (xm 1)
    obtain ⟨i1, i2⟩ := unit_inv _ dm (by rw [hd]; exact hyd)
    have e : q * x 1 / (x 0 - x 1) = (q : F) * (x 1 / c) * ((x 0 - x 1) / c)⁻¹ := by field_simp
    refine ⟨q * x 1 / (x 0 - x 1), mul_div_cancel₀ _ hdF, ?_, ?_⟩
    · rw [e]; exact mul_mem (mul_mem (qm q) (xm 1)) i1
    · rw [e, red_mul (mul_mem (qm q) (xm 1)) i1, red_mul (qm q) (xm 1), i2, hd, red_natCast,
        mul_inv_eq_iff_eq_mul₀ hyd]
      linear_combination -hy01
  -- the parameter that makes the fit exact at two entries
  obtain ⟨z, hz, hzA, hza⟩ : ∃ z : F, x 1 * rf (z + 1) q - x 0 * rf z q = D ∧ z ∈ A ∧
      red A z = a := by
    let P : F[X] := (Polynomial.X - Polynomial.C β) * rf (Polynomial.X + Polynomial.C 1) (q - 1) +
      Polynomial.C (D / (x 0 - x 1))
    have hm : (rf (Polynomial.X + Polynomial.C (1 : F)) (q - 1)).Monic :=
      monic_prod_of_monic _ _ fun i _ => by
        have := monic_X_add_C ((1 : F) + i)
        simpa [add_assoc] using this
    have hM : P.Monic := by
      refine ((monic_X_sub_C β).mul hm).add_of_left ?_
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree ((monic_X_sub_C β).mul hm).ne_zero, (monic_X_sub_C β).natDegree_mul hm,
        natDegree_X_sub_C]
      exact_mod_cast (by omega)
    have evP : ∀ z, P.eval z = (z - β) * rf (z + 1) (q - 1) + D / (x 0 - x 1) := fun z => by
      simp [P, eval_rf]
    have vx : A.valuation (x 0 - x 1) = A.valuation c := by
      have h1 := unit_v ((x 0 - x 1) / c) (by rw [sub_div]; exact sub_mem (xm 0) (xm 1)) (by rw [hd]; exact hyd)
      rw [← div_mul_cancel₀ (x 0 - x 1) hc0, map_mul, h1, one_mul]
    obtain ⟨z, h0, hv⟩ := root_near (A := A) hM (β := β) (by
      rw [evP, sub_self, zero_mul, zero_add, v_div_lt hdF, vx]
      exact (mem_iff.mp DA).trans_lt hc1)
    have hm' : β - z ∈ A := mem_iff.mpr hv.le
    have hzA : z ∈ A := by have := sub_mem hβA hm'; rwa [sub_sub_cancel] at this
    refine ⟨z, ?_, hzA, ?_⟩
    · rw [evP] at h0
      have a1 := rf_succ (z + 1) (q - 1)
      have a2 := rf_succ' z (q - 1)
      rw [Nat.sub_add_cancel (by omega)] at a1 a2
      rw [Nat.cast_sub (by omega), Nat.cast_one] at a1
      field_simp at h0
      rw [a1, a2]
      linear_combination -h0 - rf (z + 1) (q - 1) * hβd
    · have := (red_eq_zero hm').mpr hv
      rw [red_sub hβA hzA, hβa] at this
      exact (sub_eq_zero.mp this).symm
  have znA : ∀ n : ℕ, z + n ∈ A := fun n => add_mem hzA (natCast_mem A n)
  have znr : ∀ n : ℕ, red A (z + n) = a + n := fun n => by
    rw [red_add hzA (natCast_mem A n), hza, red_natCast]
  have zi : ∀ n : ℕ, (z + n)⁻¹ ∈ A ∧ red A (z + n)⁻¹ = wb n := fun n => by
    have := unit_inv _ (znA n) (by rw [znr]; exact na n)
    rwa [znr] at this
  have zn0 : ∀ n : ℕ, z + n ≠ 0 := fun n h => na n (by rw [← znr, h, red_zero])
  let w : ℕ → F := fun n => (z + n)⁻¹
  have hw : ∀ n : ℕ, w n * (z + n) = 1 := fun n => inv_mul_cancel₀ (zn0 n)
  set u := fs w q with hu
  have wA : ∀ n, w n ∈ A := fun n => (zi n).1
  have uA : ∀ n, u n ∈ A := fs_mem wA q
  have ur : ∀ n, red A (u n) = fs wb q n := fun n => by
    rw [hu, red_fs wA]; congr 1; exact funext fun n => (zi n).2
  have ru : ∀ n : ℕ, rf (z + n) q * u n = 1 := fun n => by
    have := rf_mul_fs hw q n; rwa [add_comm (n : F)] at this
  -- the constant
  obtain ⟨C', hC'⟩ : ∃ C', C' = x 0 * rf z q := ⟨_, rfl⟩
  have C'c : C' / c = x 0 / c * rf z q := by rw [hC']; ring
  have C'A : C' / c ∈ A := by rw [C'c]; exact mul_mem (xm 0) (red_rf hzA q).1
  have C'r : red A (C' / c) = C := by
    have := (hH 0).2
    rw [C'c, red_mul (xm 0) (red_rf hzA q).1, (red_rf hzA q).2, hza, ← this]; simp
  have C'v : A.valuation C' = A.valuation c := by
    rw [← div_mul_cancel₀ C' hc0, map_mul, unit_v _ C'A (by rw [C'r]; exact hC), one_mul]
  have C'1 : 1 < A.valuation C' := C'v ▸ hc1
  have C'0 : C' ≠ 0 := by rintro rfl; simp at C'1
  -- the exact solution, divided by `C'`
  let v : ℕ → F := fun n => (1 + D / C' * n) * u n
  have small : A.valuation (D / C') < 1 := (v_div_lt C'0).mpr ((mem_iff.mp DA).trans_lt C'1)
  have DC : D / C' ∈ A := mem_iff.mpr small.le
  have fA : ∀ n : ℕ, 1 + D / C' * n ∈ A := fun n => add_mem (one_mem A) (mul_mem DC (qm n))
  have vA : ∀ n, v n ∈ A := fun n => mul_mem (fA n) (uA n)
  have vr : ∀ n, red A (v n) = fs wb q n := fun n => by
    simp only [v]
    rw [red_mul (fA n) (uA n), red_add (one_mem A) (mul_mem DC (qm n)), red_mul DC (qm n),
      (red_eq_zero DC).mpr small, red_one, ur]; ring
  have hq1 : (q : F) - 1 ≠ 0 := qsub_ne hq
  have hD0 : D ≠ 0 := D_ne hq
  have yX : ∀ n : ℕ, C' * v n = X q (z + n) ((C' / D - z) / (q - 1)) := fun n => by
    have r := ru n
    have r0 : rf (z + n) q ≠ 0 := left_ne_zero_of_mul_eq_one r
    rw [X, eq_div_iff r0, ← hD]
    simp only [v]
    field_simp
    linear_combination (C' + D * n) * r
  have hyR : Rel q (wittRow F q) (fun n => C' * v n) := by
    rw [funext yX]; exact rel_X (by omega) _ zn0
  let e : ℕ → F := fun n => x n - C' * v n
  have ev : ∀ n, A.valuation (e n) < A.valuation C' := fun n => by
    have e1 : e n / c = x n / c - C' / c * v n := by simp only [e]; ring
    have em : e n / c ∈ A := by rw [e1]; exact sub_mem (xm n) (mul_mem C'A (vA n))
    rw [C'v, ← v_div_lt hc0, ← red_eq_zero em, e1, red_sub (xm n) (mul_mem C'A (vA n)),
      red_mul C'A (vA n), C'r, vr]
    change y n - _ = 0
    rw [yf]; ring
  have r0 := ru 0
  have r1 := ru 1
  simp only [Nat.cast_zero, add_zero, Nat.cast_one] at r0 r1
  have e0 : e 0 = 0 := by
    simp only [e, v]
    rw [hC']; simp only [Nat.cast_zero, mul_zero, add_zero, one_mul]
    linear_combination -x 0 * r0
  have e1 : e 1 = 0 := by
    simp only [e, v, Nat.cast_one, mul_one]
    have : C' * ((1 + D / C') * u 1) = (C' + D) * u 1 := by field_simp
    rw [this]
    linear_combination -x 1 * r1 + u 1 * hz - u 1 * hC'
  have eqn : ∀ n k, 1 ≤ k → C' * LL q k v e n + BB q k e e n +
      wittRow F q k * dl (q + k) e n = 0 := by
    intro n k hk
    have hx' : Rel q (wittRow F q) (fun n => C' * v n + e n) := by
      have : (fun n => C' * v n + e n) = x := funext fun n => by simp only [e]; ring
      rwa [this]
    have h1 := rel_iff.mp hx' n k hk
    have h2 := rel_iff.mp hyR n k hk
    simp only [BB, dl_fadd, dl_smul] at h1 h2
    simp only [LL, BB]
    linear_combination h1 - h2
  have hbA := witt_memA (q := q) hA
  have h2u : ∀ n, A.valuation (2 * v n - v (n + 1)) = 1 := fun n => by
    have two : (2 : F) ∈ A := by exact_mod_cast natCast_mem A 2
    have m2 : (2 : F) * v n ∈ A := mul_mem two (vA n)
    refine unit_v _ (sub_mem m2 (vA _)) fun r => ?_
    have r2 : red A (2 : F) = 2 := by exact_mod_cast red_natCast (A := A) 2
    rw [red_sub m2 (vA _), red_mul two (vA n), r2, vr, vr] at r
    have st := fs_step hwb q n
    have n2 := na (n + 2 * q)
    have : fs wb q n * (a + (n + 2 * q : ℕ)) = 0 := by
      push_cast; linear_combination (a + n + q) * r + st
    exact mul_ne_zero (ub0 n) n2 this
  obtain ⟨m, _, hmx⟩ := exists_max_image (range (q + 1)) (fun i => A.valuation (e i)) ⟨0, by simp⟩
  have bound := err_bound' (q := q) (g := A.valuation (e m)) (by omega) hbA vA C'1 h2u ev
    (fun n => eqn n 1 le_rfl) fun i hi => hmx i (by simpa [Nat.lt_succ_iff] using hi)
  have em : e m = 0 := by
    by_contra s0
    have esA : ∀ n, e n / e m ∈ A := fun n => mem_iff.mpr (v_div_le s0 (bound n))
    have lin : ∀ n k, 1 ≤ k → LL q k (fs wb q) (fun i => red A (e i / e m)) n +
        (0 : ℕ → ResidueField A) k * dl (q + k) (fs wb q) n = 0 := by
      intro n k hk
      have h := eqn n k hk
      have mL : LL q k v (fun i => e i / e m) n ∈ A :=
        add_mem (BB_mem vA esA _ _ _) (BB_mem esA vA _ _ _)
      have key : LL q k v (fun i => e i / e m) n =
          -(e n / C' * (dl k e (n + q) / e m)) + dl k e n / e m * (e (n + (q + k)) / C')
            - wittRow F q k * (dl (q + k) e n / e m) / C' := by
        simp only [LL, BB, dl_div] at h ⊢
        field_simp
        linear_combination h
      have dA : ∀ k n, A.valuation (dl k e n / e m) ≤ 1 := fun k n =>
        v_div_le s0 (v_dl_le fun _ _ => bound _)
      have eC : ∀ n, A.valuation (e n / C') < 1 := fun n => (v_div_lt C'0).mpr (ev n)
      have small : A.valuation (LL q k v (fun i => e i / e m) n) < 1 := by
        rw [key]
        refine (A.valuation.map_sub _ _).trans_lt (max_lt ((A.valuation.map_add _ _).trans_lt
          (max_lt ?_ ?_)) ?_)
        · rw [Valuation.map_neg, map_mul]
          exact (mul_le_mul_right (dA _ _) _).trans_lt (by rw [mul_one]; exact eC n)
        · rw [map_mul]
          exact (mul_le_mul_left (dA _ _) _).trans_lt (by rw [one_mul]; exact eC _)
        · rw [v_div_lt C'0, map_mul]
          exact (mul_le_mul' (mem_iff.mp (hbA k)) (dA _ _)).trans_lt (by rw [one_mul]; exact C'1)
      have r := (red_eq_zero mL).mpr small
      have fu : (fun i => red A (v i)) = fs wb q := funext vr
      rw [LL, red_add (BB_mem vA esA _ _ _) (BB_mem esA vA _ _ _), red_BB vA esA, red_BB esA vA,
        fu] at r
      rw [Pi.zero_apply, zero_mul, add_zero]
      exact r
    have := (linear_lemma hq hwb lin).2 rfl (by rw [e0, zero_div, red_zero])
      (by rw [e1, zero_div, red_zero]) m
    rw [div_self s0, red_one] at this
    exact one_ne_zero this
  refine ⟨z, C', fun n => ⟨zn0 n, ?_⟩⟩
  have en : e n = 0 := by
    have := bound n
    rw [em, map_zero, le_zero_iff] at this
    exact (map_eq_zero _).mp this
  have hxn : x n = C' * v n := sub_eq_zero.mp en
  have : C' * v n = (C' + D * n) * u n := by simp only [v]; field_simp
  rw [hxn, this]
  linear_combination (C' + D * n) * ru n

end Fit
end Action
