import Chain.Linear
import Chain.Red

/-! # P4: a ray whose top residues are hypergeometric forces a model row -/

set_option linter.unusedSectionVars false

namespace Chain
open Finset IsLocalRing

section Reduce
variable {F : Type*} [Field F] {A : ValuationSubring F}

lemma dl_mem {x : ℕ → F} (h : ∀ n, x n ∈ A) (k n : ℕ) : dl k x n ∈ A :=
  mem_iff.mpr (v_dl_le fun _ _ => mem_iff.mp (h _))

lemma red_dl' {x : ℕ → F} (h : ∀ n, x n ∈ A) (k n : ℕ) :
    red A (dl k x n) = dl k (fun i => red A (x i)) n := red_dl fun _ _ => h _

lemma red_BB {x y : ℕ → F} (hx : ∀ n, x n ∈ A) (hy : ∀ n, y n ∈ A) (q k n : ℕ) :
    red A (BB q k x y n) = BB q k (fun i => red A (x i)) (fun i => red A (y i)) n := by
  have a := dl_mem hx k
  have b := dl_mem hy k
  rw [BB, red_sub (mul_mem (hx _) (b _)) (mul_mem (a _) (hy _)), red_mul (hx _) (b _),
    red_mul (a _) (hy _), red_dl' hx, red_dl' hy]; rfl

lemma BB_mem {x y : ℕ → F} (hx : ∀ n, x n ∈ A) (hy : ∀ n, y n ∈ A) (q k n : ℕ) :
    BB q k x y n ∈ A :=
  sub_mem (mul_mem (hx _) (dl_mem hy _ _)) (mul_mem (dl_mem hx _ _) (hy _))

lemma fs_mem {w : ℕ → F} (h : ∀ n, w n ∈ A) (m n : ℕ) : fs w m n ∈ A := prod_mem fun _ _ => h _

lemma red_fs {w : ℕ → F} (h : ∀ n, w n ∈ A) (m n : ℕ) :
    red A (fs w m n) = fs (fun i => red A (w i)) m n := by
  induction m with
  | zero => simpa [fs] using red_one
  | succ m ih => rw [fs_add, fs_add, red_mul (fs_mem h _ _) (fs_mem h _ _), ih, fs_one, fs_one]

lemma rf_mul_fs {κ : Type*} [Field κ] {w : ℕ → κ} {z : κ} (hw : ∀ n : ℕ, w n * (z + n) = 1)
    (m n : ℕ) : rf ((n : κ) + z) m * fs w m n = 1 := by
  rw [rf, fs, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  have := hw (n + i); push_cast at this; linear_combination this

/-- The relation for `C'u + e`. -/
lemma rel_split [CharZero F] {q : ℕ} {b u e : ℕ → F} {C' : F} (hu : ∀ k n, BB q k u u n = 0)
    (hx : Rel q b (fun n => C' * u n + e n)) (n k : ℕ) (hk : 1 ≤ k) :
    C' * LL q k u e n + BB q k e e n + b k * (C' * dl (q + k) u n + dl (q + k) e n) = 0 := by
  have h := rel_iff.mp hx n k hk
  have h2 := hu k n
  simp only [BB, dl_fadd, dl_smul] at h
  simp only [LL, BB] at h2 ⊢
  linear_combination h - C' ^ 2 * h2

end Reduce

section Main
variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] {q : ℕ} {b : ℕ → K}
  {A : ValuationSubring F}

lemma resHom_apply (hA : ∀ c : K, algebraMap K F c ∈ A) (c : K) :
    resHom A hA c = red A (algebraMap K F c) := by rw [red_of_mem (hA c)]; rfl

lemma map_rf {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : R) (m : ℕ) :
    φ (rf z m) = rf (φ z) m := by simp [rf, map_prod]

/-- All errors are bounded by the first `q+1` of them and `1`. -/
lemma err_bound {b u e : ℕ → F} {C' s : F} [CharZero F] (hq : 1 ≤ q) (hbA : ∀ k, b k ∈ A) (hu : ∀ n, u n ∈ A)
    (hC : 1 < A.valuation C') (hs : 1 ≤ A.valuation s)
    (h2 : ∀ n, A.valuation (2 * u n - u (n + 1)) = 1)
    (he : ∀ n, A.valuation (e n) < A.valuation C')
    (h : ∀ n, C' * LL q 1 u e n + BB q 1 e e n +
      b 1 * (C' * dl (q + 1) u n + dl (q + 1) e n) = 0)
    (h0 : ∀ i ≤ q, A.valuation (e i) ≤ A.valuation s) (n : ℕ) :
    A.valuation (e n) ≤ A.valuation s := by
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
    have E0 : 0 < v E := zero_lt_one.trans (hs.trans_lt hlt)
    have g : v (C' * (2 * u n - u (n + 1)) * E) = v C' * v E := by rw [map_mul, map_mul, h2, mul_one]
    have eq : C' * (2 * u n - u (n + 1)) * E =
        C' * (u n * e (n + q)) + C' * (e n * (u (n + q) - u (n + q + 1))) +
        C' * ((e (n + 1) - e n) * u (n + q + 1)) + e n * (e (n + q) - E) + (e (n + 1) - e n) * E +
        C' * (b 1 * dl (q + 1) u n) + b 1 * dl (q + 1) e n := by
      simp only [LL, BB, dl_one, ← add_assoc] at hn
      linear_combination -hn
    have big : ∀ t : F, v t ≤ v s → v (C' * t) < v C' * v E := fun t ht => by
      rw [map_mul]; exact mul_lt_mul_of_pos_left (ht.trans_lt hlt) C0
    have m1 : ∀ s' t : F, v s' ≤ 1 → v t ≤ v s → v (s' * t) ≤ v s := fun s' t a b => by
      rw [map_mul]; exact (mul_le_mul' a b).trans (one_mul _).le
    have sb : ∀ s' t : F, ∀ g, v s' ≤ g → v t ≤ g → v (s' - t) ≤ g := fun s' t g a b =>
      (A.valuation.map_sub _ _).trans (max_le a b)
    have en := ih n (by omega)
    have enq := ih (n + q) (by omega)
    have d1 : v (e (n + 1) - e n) ≤ v s := sb _ _ _ (ih (n + 1) (by omega)) en
    have d2 : v (e (n + 1) - e n) < v C' := (A.valuation.map_sub _ _).trans_lt (max_lt (he _) (he _))
    have : v (C' * (2 * u n - u (n + 1)) * E) < v C' * v E := by
      rw [eq]
      have ad : ∀ s' t : F, v s' < v C' * v E → v t < v C' * v E → v (s' + t) < v C' * v E :=
        fun s' t a b => (A.valuation.map_add _ _).trans_lt (max_lt a b)
      refine ad _ _ (ad _ _ (ad _ _ (ad _ _ (ad _ _ (ad _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · exact big _ (m1 _ _ (uv _) enq)
      · refine big _ ?_
        rw [mul_comm]; exact m1 _ _ (sb _ _ _ (uv _) (uv _)) en
      · refine big _ ?_
        rw [mul_comm]; exact m1 _ _ (uv _) d1
      · rw [map_mul]
        refine (mul_le_mul_right (sb _ _ (v E) (enq.trans hlt.le) le_rfl) _).trans_lt ?_
        exact mul_lt_mul_of_pos_right (he n) E0
      · rw [map_mul]; exact mul_lt_mul_of_pos_right d2 E0
      · exact big _ ((mem_iff.mp (mul_mem (hbA 1) (dl_mem hu _ _))).trans hs)
      · rw [map_mul]
        have : v (dl (q + 1) e n) ≤ v E := v_dl_le fun i hi => by
          rcases eq_or_lt_of_le hi with rfl | hi
          · exact le_rfl
          · exact (ih (n + i) (by omega)).trans hlt.le
        refine (mul_le_mul' (mem_iff.mp (hbA 1)) this).trans_lt ?_
        exact mul_lt_mul_of_pos_right hC E0
    exact absurd g this.ne

/-- P4. -/
theorem witt_ray (hq : 2 ≤ q) (hb0 : b 0 = 0) (hA : ∀ c : K, algebraMap K F c ∈ A) {x : ℕ → F}
    (hx : Rel q (fun k => algebraMap K F (b k)) x) {c : F} (hc : c ∉ A)
    (hmax : ∀ n, A.valuation (x n) ≤ A.valuation c) {a C : ResidueField A} (hC : C ≠ 0)
    (hH : ∀ n : ℕ, (n : ResidueField A) + a ≠ 0 ∧ red A (x n / c) * rf ((n : ResidueField A) + a) q = C) :
    IsModel q b := by
  have := charZero_residue A hA
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hc1 := not_mem_iff.mp hc
  have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_mem A)
  have hqk : (q : ResidueField A) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have na : ∀ n : ℕ, a + n ≠ 0 := fun n => by rw [add_comm]; exact (hH n).1
  -- reduced solution
  set y : ℕ → ResidueField A := fun n => red A (x n / c) with hy
  have xm : ∀ n, x n / c ∈ A := fun n => mem_iff.mpr (v_div_le hc0 (hmax n))
  let wb : ℕ → ResidueField A := fun n => (a + n)⁻¹
  have hwb : ∀ n : ℕ, wb n * (a + n) = 1 := fun n => inv_mul_cancel₀ (na n)
  have yf : ∀ n, y n = C * fs wb q n := fun n => by
    have h1 := (hH n).2
    have h2 := rf_mul_fs hwb q n
    linear_combination fs wb q n * h1 - y n * h2
  have ub0 := fs_ne hwb q
  have ybs := fs_step hwb q 0
  simp only [Nat.cast_zero, add_zero, zero_add] at ybs
  have aq := na q
  -- the lifted parameter
  have hd : red A ((x 0 - x 1) / c) = y 0 - y 1 := by rw [sub_div, red_sub (xm 0) (xm 1)]
  have hy01 : (y 0 - y 1) * a = q * y 1 := by rw [yf, yf]; linear_combination -C * ybs
  have hyd : y 0 - y 1 ≠ 0 := by
    have : (y 0 - y 1) * (a + q) = q * y 0 := by rw [yf, yf]; linear_combination -C * ybs
    exact left_ne_zero_of_mul (this ▸ mul_ne_zero hqk (by rw [yf]; exact mul_ne_zero hC (ub0 0)))
  have hdF : x 0 - x 1 ≠ 0 := by
    intro h; rw [h, zero_div, red_zero] at hd; exact hyd hd.symm
  have unit_inv : ∀ t : F, t ∈ A → red A t ≠ 0 → t⁻¹ ∈ A ∧ red A t⁻¹ = (red A t)⁻¹ := by
    intro t ht h
    have h1 : A.valuation t = 1 :=
      le_antisymm (mem_iff.mp ht) (not_lt.mp fun h' => h ((red_eq_zero ht).mpr h'))
    have t0 : t ≠ 0 := by rintro rfl; exact h red_zero
    have m : t⁻¹ ∈ A := mem_iff.mpr (by rw [map_inv₀, h1, inv_one])
    refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← red_mul m ht, inv_mul_cancel₀ t0, red_one]
  obtain ⟨z, hzd, hzA, hza⟩ : ∃ z : F, (x 0 - x 1) * z = q * x 1 ∧ z ∈ A ∧ red A z = a := by
    have dm : (x 0 - x 1) / c ∈ A := by rw [sub_div]; exact sub_mem (xm 0) (xm 1)
    obtain ⟨i1, i2⟩ := unit_inv _ dm (by rw [hd]; exact hyd)
    have e : q * x 1 / (x 0 - x 1) = (q : F) * (x 1 / c) * ((x 0 - x 1) / c)⁻¹ := by field_simp
    have qm := natCast_mem A q
    refine ⟨q * x 1 / (x 0 - x 1), mul_div_cancel₀ _ hdF, ?_, ?_⟩
    · rw [e]; exact mul_mem (mul_mem qm (xm 1)) i1
    · rw [e, red_mul (mul_mem qm (xm 1)) i1, red_mul qm (xm 1), i2, hd, red_natCast,
        mul_inv_eq_iff_eq_mul₀ hyd]
      linear_combination -hy01
  have znA : ∀ n : ℕ, z + n ∈ A := fun n => add_mem hzA (natCast_mem A n)
  have znr : ∀ n : ℕ, red A (z + n) = a + n := fun n => by
    rw [red_add hzA (natCast_mem A n), hza, red_natCast]
  have zi : ∀ n : ℕ, (z + n)⁻¹ ∈ A ∧ red A (z + n)⁻¹ = wb n := fun n => by
    have := unit_inv _ (znA n) (by rw [znr]; exact na n)
    rwa [znr] at this
  let w : ℕ → F := fun n => (z + n)⁻¹
  have hw : ∀ n : ℕ, w n * (z + n) = 1 := fun n => inv_mul_cancel₀ fun h => na n (by
    rw [← znr, h, red_zero])
  have wA : ∀ n, w n ∈ A := fun n => (zi n).1
  set u := fs w q with hu
  have uA : ∀ n, u n ∈ A := fs_mem wA q
  have ur : ∀ n, red A (u n) = fs wb q n := fun n => by
    rw [hu, red_fs wA]; congr 1; exact funext fun n => (zi n).2
  have u0 : u 0 ≠ 0 := fs_ne hw q 0
  obtain ⟨u0i, u0r⟩ := unit_inv _ (uA 0) (by rw [ur]; exact ub0 0)
  obtain ⟨C', hC'⟩ : ∃ C', C' = x 0 / u 0 := ⟨_, rfl⟩
  have C'c : C' / c = x 0 / c * (u 0)⁻¹ := by rw [hC']; field_simp
  have C'A : C' / c ∈ A := by rw [C'c]; exact mul_mem (xm 0) u0i
  have C'r : red A (C' / c) = C := by
    rw [C'c, red_mul (xm 0) u0i, u0r, ur]
    change y 0 * _ = C
    rw [yf]; exact mul_inv_cancel_right₀ (ub0 0) C
  have C'v : A.valuation C' = A.valuation c := by
    have h1 : A.valuation (C' / c) = 1 :=
      le_antisymm (mem_iff.mp C'A) (not_lt.mp fun h' => hC (C'r ▸ (red_eq_zero C'A).mpr h'))
    rw [← div_mul_cancel₀ C' hc0, map_mul, h1, one_mul]
  have C'1 : 1 < A.valuation C' := C'v ▸ hc1
  have C'0 : C' ≠ 0 := by rintro rfl; simp at C'1
  -- the errors
  let e : ℕ → F := fun n => x n - C' * u n
  have ev : ∀ n, A.valuation (e n) < A.valuation C' := fun n => by
    have e1 : e n / c = x n / c - C' / c * u n := by simp only [e]; ring
    have em : e n / c ∈ A := by rw [e1]; exact sub_mem (xm n) (mul_mem C'A (uA n))
    rw [C'v, ← v_div_lt hc0, ← red_eq_zero em, e1, red_sub (xm n) (mul_mem C'A (uA n)),
      red_mul C'A (uA n), C'r, ur]
    change y n - _ = 0
    rw [yf]; ring
  have e0 : e 0 = 0 := by simp only [e]; rw [hC', div_mul_cancel₀ _ u0, sub_self]
  have e1 : e 1 = 0 := by
    have s := fs_step hw q 0
    simp only [Nat.cast_zero, add_zero, zero_add] at s
    have zq : z + q ≠ 0 := right_ne_zero_of_mul_eq_one (hw q)
    have h0 : x 0 = C' * u 0 := by rw [hC', div_mul_cancel₀ _ u0]
    refine (mul_eq_zero.1 (?_ : e 1 * (z + q) = 0)).resolve_right zq
    simp only [e]
    linear_combination -C' * s + z * h0 - hzd
  have hx' : Rel q (fun k => algebraMap K F (b k)) (fun n => C' * u n + e n) := by
    have : (fun n => C' * u n + e n) = x := funext fun n => by simp only [e]; ring
    rwa [this]
  have eqn := rel_split (fun k n => BB_fs hw q k n) hx'
  have hbA : ∀ k, algebraMap K F (b k) ∈ A := fun k => hA _
  -- the scale
  obtain ⟨s, hs1, hs0, hsc⟩ : ∃ s : F, 1 ≤ A.valuation s ∧
      (∀ i ≤ q, A.valuation (e i) ≤ A.valuation s) ∧
      (s = 1 ∨ 1 < A.valuation s ∧ ∃ i, s = e i) := by
    obtain ⟨m, _, h⟩ := exists_max_image (range (q + 1)) (fun i => A.valuation (e i)) ⟨0, by simp⟩
    have h : ∀ i ≤ q, A.valuation (e i) ≤ A.valuation (e m) := fun i hi =>
      h i (by simpa [Nat.lt_succ_iff] using hi)
    rcases le_or_gt (A.valuation (e m)) 1 with h1 | h1
    · exact ⟨1, by simp, fun i hi => by simpa using (h i hi).trans h1, Or.inl rfl⟩
    · exact ⟨e m, h1.le, h, Or.inr ⟨h1, m, rfl⟩⟩
  have s0 : s ≠ 0 := by rintro rfl; simp at hs1
  have h2u : ∀ n, A.valuation (2 * u n - u (n + 1)) = 1 := fun n => by
    have m2 : (2 : F) * u n ∈ A := mul_mem (by exact_mod_cast natCast_mem A 2) (uA n)
    refine le_antisymm (mem_iff.mp (sub_mem m2 (uA _))) (not_lt.mp fun h' => ?_)
    have r := (red_eq_zero (sub_mem m2 (uA _))).mpr h'
    have r2 : red A (2 : F) = 2 := by exact_mod_cast red_natCast (A := A) 2
    rw [red_sub m2 (uA _), red_mul (by exact_mod_cast natCast_mem A 2) (uA n), r2, ur, ur] at r
    have st := fs_step hwb q n
    have n2 := na (n + 2 * q)
    have : fs wb q n * (a + (n + 2 * q : ℕ)) = 0 := by
      push_cast; linear_combination (a + n + q) * r + st
    exact mul_ne_zero (ub0 n) n2 this
  have bound := err_bound (q := q) (by omega) hbA uA C'1 hs1 h2u ev (fun n => eqn n 1 le_rfl) hs0
  have esA : ∀ n, e n / s ∈ A := fun n => mem_iff.mpr (v_div_le s0 (bound n))
  have bsA : ∀ k, algebraMap K F (b k) / s ∈ A := fun k =>
    mem_iff.mpr (v_div_le s0 ((mem_iff.mp (hbA k)).trans hs1))
  have C's : C' * s ≠ 0 := mul_ne_zero C'0 s0
  have lin : ∀ n k, 1 ≤ k → LL q k (fs wb q) (fun i => red A (e i / s)) n +
      red A (algebraMap K F (b k) / s) * dl (q + k) (fs wb q) n = 0 := by
    intro n k hk
    have h := eqn n k hk
    have mL : LL q k u (fun i => e i / s) n + algebraMap K F (b k) / s * dl (q + k) u n ∈ A :=
      add_mem (add_mem (BB_mem uA esA _ _ _) (BB_mem esA uA _ _ _)) (mul_mem (bsA k) (dl_mem uA _ _))
    have key : LL q k u (fun i => e i / s) n + algebraMap K F (b k) / s * dl (q + k) u n =
        -(e n / C' * (dl k e (n + q) / s)) + dl k e n / s * (e (n + (q + k)) / C')
          - algebraMap K F (b k) * (dl (q + k) e n / s) / C' := by
      simp only [LL, BB, dl_div] at h ⊢
      field_simp
      linear_combination h
    have dA : ∀ k n, A.valuation (dl k e n / s) ≤ 1 := fun k n =>
      v_div_le s0 (v_dl_le fun _ _ => bound _)
    have eC : ∀ n, A.valuation (e n / C') < 1 := fun n => (v_div_lt C'0).mpr (ev n)
    have small : A.valuation (LL q k u (fun i => e i / s) n +
        algebraMap K F (b k) / s * dl (q + k) u n) < 1 := by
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
    have fu : (fun i => red A (u i)) = fs wb q := funext ur
    rw [LL, red_add (add_mem (BB_mem uA esA _ _ _) (BB_mem esA uA _ _ _))
      (mul_mem (bsA k) (dl_mem uA _ _)), red_add (BB_mem uA esA _ _ _) (BB_mem esA uA _ _ _), red_BB uA esA, red_BB esA uA,
      red_mul (bsA k) (dl_mem uA _ _), red_dl' uA, fu] at r
    exact r
  obtain ⟨⟨σ, hσ⟩, triv⟩ := linear_lemma hq hwb lin
  rcases hsc with rfl | ⟨hs, i, rfl⟩
  · let φ := resHom A hA
    have hφ : ∀ k, 1 ≤ k → φ (b k) = σ * (k / rf ((k : ResidueField A) + q - 1) q) := fun k hk => by
      rw [← hσ k hk, div_one]; exact resHom_apply hA _
    refine ⟨hb0, b 1 * rf ((1 : K) + q - 1) q, Or.inr (Or.inr fun j hj => φ.injective ?_)⟩
    have h1 := hφ 1 le_rfl
    have r1 : rf ((1 : ResidueField A) + q - 1) q ≠ 0 := by
      rw [show (1 : ResidueField A) + q - 1 = q by ring]; exact rf_nat_ne (by omega) _
    rw [hφ j hj, map_div₀, map_mul, map_mul, map_rf, map_rf, h1]
    simp only [map_sub, map_add, map_natCast, map_one, Nat.cast_one]
    field_simp
  · exfalso
    have b0 : ∀ k, red A (algebraMap K F (b k) / e i) = 0 := fun k =>
      (red_eq_zero (bsA k)).mpr ((v_div_lt s0).mpr ((mem_iff.mp (hbA k)).trans_lt hs))
    have := triv (b0 1) (by rw [e0, zero_div, red_zero]) (by rw [e1, zero_div, red_zero]) i
    rw [div_self s0, red_one] at this
    exact one_ne_zero this

end Main
end Chain
