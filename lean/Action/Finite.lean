import Action.Basic
import Chain.Finite
import Chain.Witt

/-! # Witt actions with finitely many values are constant -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Scalars given by a rational function with a pole take infinitely many values. -/
lemma infinite_range {β : ℕ → K} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {P Q : K[X]} {z : K}
    (hP : P.eval z = 0) (hQ : Q.eval z ≠ 0)
    (h : ∀ m, β m * P.eval (φ m : K) = Q.eval (φ m : K)) : (Set.range β).Infinite := by
  intro hf
  have : ∀ᶠ m in atTop, ∀ c ∈ Set.range β, β m ≠ c := by
    rw [eventually_all_finite hf]
    intro c _
    have h0 : C c * P - Q ≠ 0 := by
      intro h0
      have := congrArg (eval z) h0
      simp [hP] at this
      exact hQ this
    filter_upwards [hφ.eventually (ev_ne h0)] with m hm hc
    apply hm
    simp [← h, hc]
  obtain ⟨m, hm⟩ := this.exists
  exact hm _ ⟨m, rfl⟩ rfl

/-- The denominator of the Witt row, as a polynomial. -/
lemma eval_rf (p : K[X]) (q : ℕ) (z : K) : (rf p q).eval z = rf (p.eval z) q := by
  simp [rf, eval_prod]

lemma eigen {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (W : Submodule K V)
    (L P : V →ₗ[K] V) (hP : ∀ w ∈ W, P w = 0 → w = 0) {f : ℕ → V} {β : ℕ → K}
    (hβ : (Set.range β).Infinite) (hf : ∀ j, f j ∈ W) (h : ∀ j, L (f j) = β j • P (f j)) :
    ∃ j, f j = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨G, hG⟩ := (P ∘ₗ W.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun w hw => Subtype.ext (hP w w.2 hw))
  let T : Module.End K W := G ∘ₗ L ∘ₗ W.subtype
  apply hβ
  refine (Module.End.finite_spectrum T).subset ?_
  rintro _ ⟨j, rfl⟩
  apply Module.End.HasEigenvalue.mem_spectrum
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨f j, hf j⟩) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have := LinearMap.congr_fun hG ⟨f j, hf j⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    change G (L (f j)) = _
    rw [h, map_smul, this]
  · intro h0
    exact hne j (congrArg Subtype.val h0)

section Cyclic
variable {M : ℕ} [NeZero M]

/-- `Δ` on cyclic sequences. -/
def delL : (ZMod M → K) →ₗ[K] (ZMod M → K) where
  toFun := del
  map_add' f g := by ext n; simp [del]; ring
  map_smul' c f := by ext n; simp [del]; ring

omit [CharZero K] in
lemma const_cyc {w : ZMod M → K} (h : del w = 0) (n : ZMod M) : w n = w 0 := by
  rw [← ZMod.natCast_zmod_val n]
  generalize n.val = m
  induction m with
  | zero => simp
  | succ m ih =>
    have := congrFun h (m : ZMod M)
    simp only [del, Pi.zero_apply] at this
    push_cast; rw [← ih]; linear_combination -this

lemma del_inj {w : ZMod M → K} (hw : w ∈ LinearMap.range (delL (K := K) (M := M)))
    (h : del w = 0) : w = 0 := by
  obtain ⟨g, rfl⟩ := hw
  have hc := const_cyc h
  have s : ∑ n, delL g n = 0 := by
    change ∑ n, (g n - g (n + 1)) = 0
    rw [sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) g).symm
  rw [sum_congr rfl fun n _ => hc n, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at s
  have := (mul_eq_zero.mp s).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne M))
  ext n; rw [hc, this]; rfl

lemma dl_inj (m : ℕ) {w : ZMod M → K} (hw : w ∈ LinearMap.range (delL (K := K) (M := M)))
    (h : dl m w = 0) : w = 0 := by
  induction m generalizing w with
  | zero => exact h
  | succ m ih =>
    rw [dl_add] at h
    exact del_inj hw (ih ⟨w, rfl⟩ h)

/-- The common eigenvalue lemma. -/
lemma cyc (q : ℕ) (y : ZMod M → K) (L : (ZMod M → K) →ₗ[K] (ZMod M → K)) {κ : ℕ → ℕ}
    {β : ℕ → K} (hβ : (Set.range β).Infinite)
    (h : ∀ j n, L (dl (κ j + 1) y) n = β j * dl (q + (κ j + 1)) y n) (n : ZMod M) :
    y n = y 0 := by
  have mem : ∀ k, dl (k + 1) y ∈ LinearMap.range (delL (K := K) (M := M)) := fun k => by
    rw [add_comm, dl_add]; exact ⟨_, rfl⟩
  have pw : ∀ k (w : ZMod M → K), (delL ^ k) w = dl k w := fun k w => by
    rw [pow_apply_eq_iterate]; rfl
  obtain ⟨j, hj⟩ := eigen (LinearMap.range (delL (K := K) (M := M))) L (delL ^ q)
    (fun w hw h => dl_inj q hw (by rw [← pw, h])) (f := fun j => dl (κ j + 1) y) hβ
    (fun j => mem _) (fun j => by ext n; rw [h, pw, dl_add]; rfl)
  rw [dl_add] at hj
  exact const_cyc (dl_inj _ ⟨y, rfl⟩ hj) n

end Cyclic

lemma witt_infinite {q : ℕ} (hq : 2 ≤ q) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h1 : ∀ m, 1 ≤ φ m) : (Set.range fun m => wittRow K q (φ m)).Infinite := by
  refine infinite_range hφ (P := rf (Polynomial.X + C ((q : K) - 1)) q)
    (Q := C (rf (q : K) q) * Polynomial.X)
    (z := 1 - q) ?_ ?_ fun m => ?_
  · rw [eval_rf]
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [rf_succ']; simp
  · have : ((q : K) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
    have h2 := rf_ne (K := K) (q := q) (by omega)
    simp only [eval_mul, eval_C, eval_X]
    exact mul_ne_zero h2 (by rwa [← neg_sub, neg_ne_zero])
  · rw [eval_rf]
    have := witt_mul (K := K) (q := q) (by omega) (φ m) (h1 m)
    simpa [add_sub_assoc] using this

/-- A cyclic Witt action is constant. -/
lemma cyclic_const {q M : ℕ} (hq : 2 ≤ q) [NeZero M] {y : ZMod M → K}
    (hy : Rel q (wittRow K q) y) (n : ZMod M) : y n = y 0 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have e : ∀ j, M * (j + 1) - 1 + 1 = M * (j + 1) := fun j =>
    Nat.sub_add_cancel (Nat.mul_pos hM (by omega))
  let L : (ZMod M → K) →ₗ[K] (ZMod M → K) :=
    { toFun := fun w n => w n * y (n + q) - y n * w (n + q)
      map_add' := fun f g => by ext n; simp; ring
      map_smul' := fun c f => by ext n; simp; ring }
  refine cyc q y L (κ := fun j => M * (j + 1) - 1) (β := fun j => wittRow K q (M * (j + 1)))
    (witt_infinite hq (tendsto_atTop_mono (fun j => ?_) tendsto_id) fun j => ?_) (fun j n => ?_) n
  · exact (Nat.le_succ j).trans (Nat.le_mul_of_pos_left _ hM)
  · exact Nat.mul_pos hM (by omega)
  · rw [e]
    have := hy n (M * (j + 1)) (Nat.mul_pos hM (by omega))
    have c : ((q + M * (j + 1) : ℕ) : ZMod M) = q := by push_cast; simp
    rw [c] at this
    change dl _ y n * y (n + q) - y n * dl _ y (n + q) = _
    linear_combination -this

/-- An eventually periodic Witt action is eventually constant. -/
lemma const_of_periodic {q M N : ℕ} (hq : 2 ≤ q) (hM : M ≠ 0) {x : ℕ → K}
    (hx : Rel q (wittRow K q) x) (h : ∀ n, N ≤ n → x (n + M) = x n) :
    ∀ n, N ≤ n → x n = x N := by
  have : NeZero M := ⟨hM⟩
  have hp : ∀ i r, x (N + (r + M * i)) = x (N + r) := by
    intro i r
    induction i with
    | zero => simp
    | succ i ih => rw [← ih, ← h (N + (r + M * i)) (by omega)]; congr 1; ring
  let y : ZMod M → K := fun z => x (N + z.val)
  have hy : ∀ m : ℕ, y m = x (N + m) := fun m => by
    change x (N + (m : ZMod M).val) = _
    rw [ZMod.val_natCast, ← hp (m / M) (m % M), Nat.mod_add_div]
  have hd : ∀ k n : ℕ, dl k y n = dl k x (N + n) := by
    intro k
    induction k with
    | zero => exact hy
    | succ k ih =>
      intro n
      have := ih (n + 1)
      push_cast at this
      rw [dl_succ, dl_succ, ih, this]; rfl
  have hr : Rel q (wittRow K q) y := by
    intro z k hk
    rw [← ZMod.natCast_zmod_val z]
    generalize z.val = n
    have := hx (N + n) k hk
    rw [← Nat.cast_add, ← Nat.cast_add, hd, hd, hd, hy, hy]
    simpa only [Nat.cast_id, add_assoc] using this
  intro n hn
  have := cyclic_const hq hr ((n - N : ℕ) : ZMod M)
  rw [hy, ← Nat.cast_zero, hy] at this
  rwa [Nat.add_sub_cancel' hn] at this

/-- Leftward extension of a constant ray. -/
lemma const_extend {q : ℕ} (hq : 2 ≤ q) {x : ℕ → K} {c : K} (hx : Rel q (wittRow K q) x)
    (h : ∀ n, 1 ≤ n → x n = c) : x 0 = c := by
  have z : ∀ k n, 1 ≤ n → dl (k + 1) x n = 0 := by
    intro k
    induction k with
    | zero => intro n hn; rw [dl_one, h n hn, h (n + 1) (by omega), sub_self]
    | succ k ih => intro n hn; rw [dl_succ, ih n hn, ih (n + 1) (by omega), sub_self]
  have o : ∀ k, dl (k + 1) x 0 = x 0 - c := by
    intro k
    induction k with
    | zero => rw [dl_one, h (0 + 1) (by omega)]
    | succ k ih => rw [dl_succ, ih, z k (0 + 1) (by omega), sub_zero]
  have r : ∀ k, (x 0 - c) * (wittRow K q (k + 1) - c) = 0 := by
    intro k
    have := hx 0 (k + 1) (by omega)
    simp only [Nat.cast_id, zero_add] at this
    rw [z k q (by omega), o, h (q + (k + 1)) (by omega), ← add_assoc, o] at this
    linear_combination this
  by_contra hne
  have h1 := (mul_eq_zero.mp (r 0)).resolve_left (sub_ne_zero.mpr hne)
  have h3 := (mul_eq_zero.mp (r 2)).resolve_left (sub_ne_zero.mpr hne)
  rw [zero_add, wittRow_one (by omega)] at h1
  have w := witt_mul (K := K) (q := q) (by omega) 3 (by omega)
  rw [show wittRow K q 3 = 1 by linear_combination h3 - h1] at w
  have a := rf_add (q : K) 2 q
  have b := rf_add (q : K) q 2
  have two : ∀ z : K, rf z 2 = z * (z + 1) := fun z => by simp [rf, prod_range_succ]
  rw [add_comm 2 q, b, two, two] at a
  have e : ((3 : ℕ) : K) + q - 1 = q + ((2 : ℕ) : K) := by push_cast; ring
  rw [e, one_mul] at w
  rw [w] at a
  have D := rf_ne (K := K) (q := q) (by omega)
  have q0 : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have q1 : (q : K) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
  apply mul_ne_zero (mul_ne_zero D q0) q1
  push_cast at a
  linear_combination a

lemma const_of_eventually {q : ℕ} (hq : 2 ≤ q) {x : ℕ → K} {c : K}
    (hx : Rel q (wittRow K q) x) (N : ℕ) (h : ∀ n, N ≤ n → x n = c) : ∀ n, x n = c := by
  induction N with
  | zero => exact fun n => h n (Nat.zero_le n)
  | succ N ih =>
    apply ih
    intro n hn
    rcases hn.eq_or_lt with rfl | hn
    · have := const_extend hq (c := c) (hx.shift N) fun n hn => h _ (by omega)
      simpa using this
    · exact h n hn

/-- The Witt entries do not lie in a finitely generated subgroup. -/
lemma witt_not_fg {q : ℕ} (hq : 2 ≤ q) {S : Submodule ℤ K} (hS : S.FG)
    (h : ∀ k, 1 ≤ k → wittRow K q k ∈ S) : False := by
  let ι : ℚ →ₗ[ℤ] K := (algebraMap ℚ K).toAddMonoidHom.toIntLinearMap
  have hι : Function.Injective ι := (algebraMap ℚ K).injective
  have hfg : (S.comap ι).FG := by
    have : IsNoetherian ℤ S := isNoetherian_of_fg_of_noetherian S hS
    let g : S.comap ι →ₗ[ℤ] S := ι.restrict fun _ h => h
    have : IsNoetherian ℤ (S.comap ι) := isNoetherian_of_injective g
      (fun a b hab => Subtype.ext (hι (congrArg Subtype.val hab)))
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨a, ha, hI⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors ℤ) hfg
  have a0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have cast : ∀ k, ι (wittRow ℚ q k) = wittRow K q k := fun k => by
    change algebraMap ℚ K _ = _
    simp [wittRow, map_div₀, map_mul, map_rf (algebraMap ℚ K)]
  set D : ℤ := rf (q : ℤ) q
  let k : ℕ := (a * D).natAbs + 1
  obtain ⟨z, hz⟩ := hI (wittRow ℚ q k) (by
    rw [Submodule.mem_comap, cast]; exact h k (by omega))
  have w := witt_mul (K := ℚ) (q := q) (by omega) k (by omega)
  set R : ℤ := rf ((k : ℤ) + q - 1) q with hR
  have cR : rf ((k : ℚ) + q - 1) q = (R : ℚ) := by
    have := map_rf (Int.castRingHom ℚ) ((k : ℤ) + q - 1) q
    simp only [eq_intCast] at this; rw [hR, this]; push_cast; rfl
  have cD : rf (q : ℚ) q = (D : ℚ) := by
    have := map_rf (Int.castRingHom ℚ) (q : ℤ) q
    simp only [eq_intCast] at this; rw [this]; push_cast; rfl
  rw [cR, cD] at w
  have key : a * D * k = z * R := by
    have hz' : (z : ℚ) = a * wittRow ℚ q k := by simpa using hz
    have : ((a * D * k : ℤ) : ℚ) = ((z * R : ℤ) : ℚ) := by
      push_cast; rw [hz']; linear_combination -(a : ℚ) * w
    exact_mod_cast this
  have pos : ∀ (t : ℤ) m, 1 ≤ t → 1 ≤ rf t m := fun t m ht => by
    have : 0 < rf t m := prod_pos fun i _ => by positivity
    omega
  have hRk : (k : ℤ) * (k + 1) ≤ R := by
    obtain ⟨p, rfl⟩ : ∃ p, q = 2 + p := ⟨q - 2, by omega⟩
    rw [hR, rf_add]
    have h1 := pos ((k : ℤ) + (2 + p : ℕ) - 1 + (2 : ℕ)) p (by push_cast; omega)
    have h2 : rf ((k : ℤ) + (2 + p : ℕ) - 1) 2 =
        ((k : ℤ) + (2 + p : ℕ) - 1) * ((k : ℤ) + (2 + p : ℕ) - 1 + 1) := by
      simp [rf, prod_range_succ]
    rw [h2]
    have h3 : (k : ℤ) * (k + 1) ≤
        ((k : ℤ) + (2 + p : ℕ) - 1) * ((k : ℤ) + (2 + p : ℕ) - 1 + 1) := by
      apply mul_le_mul <;> push_cast <;> omega
    exact h3.trans (le_mul_of_one_le_right ((by positivity : (0 : ℤ) ≤ k * (k + 1)).trans h3) h1)
  have D0 : 1 ≤ D := pos _ _ (by omega)
  have kpos : (0 : ℤ) < k := by omega
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [zero_mul] at key
    exact mul_ne_zero (mul_ne_zero a0 (by omega)) kpos.ne' key
  have h1 : |a * D| * k = |z| * R := by
    have := congrArg abs key
    rwa [abs_mul, abs_mul z, abs_of_pos kpos, abs_of_nonneg (by nlinarith : 0 ≤ R)] at this
  have h2 : |a * D| = (k : ℤ) - 1 := by
    simp only [k]; push_cast; ring
  have h3 : 1 ≤ |z| := Int.one_le_abs z0
  rw [h2] at h1
  have h4 : R ≤ |z| * R := le_mul_of_one_le_left (by nlinarith) h3
  nlinarith

/-- The value of a difference is an integer combination of values. -/
lemma dl_mem_span {x : ℕ → K} (k n : ℕ) : dl k x n ∈ Submodule.span ℤ (Set.range x) := by
  induction k generalizing n with
  | zero => exact Submodule.subset_span ⟨n, rfl⟩
  | succ k ih => rw [dl_succ]; exact sub_mem (ih _) (ih _)

/-- **Step 1.** A Witt action on a ray with finitely many values is constant. -/
theorem const_of_finite {q : ℕ} (hq : 2 ≤ q) {x : ℕ → K} (hx : Rel q (wittRow K q) x)
    (hf : FR x) : ∀ n, x n = x 0 := by
  suffices ∃ M N, M ≠ 0 ∧ ∀ n, N ≤ n → x (n + M) = x n by
    obtain ⟨M, N, hM, h⟩ := this
    have := const_of_eventually hq hx N (const_of_periodic hq hM hx h)
    intro n; rw [this n, this 0]
  by_contra hne
  refine witt_not_fg hq (S := Submodule.span ℤ (Set.range x)) (Submodule.fg_span hf) ?_
  intro k hk
  by_contra hmem
  refine hne (periodic_of_window hf (L := q + k) fun m m' hm hm' hw => ?_)
  by_contra hxx
  apply hmem
  obtain ⟨n, rfl⟩ : ∃ n, m = n + (q + k) := ⟨m - (q + k), by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', m' = n' + (q + k) := ⟨m' - (q + k), by omega⟩
  have eq : ∀ i, i < q + k → x (n + i) = x (n' + i) := fun i hi => by
    have := hw (q + k - i) (by omega) (by omega)
    rwa [show n + (q + k) - (q + k - i) = n + i by omega,
      show n' + (q + k) - (q + k - i) = n' + i by omega] at this
  have top : ∀ (m a b : ℕ), (∀ i, i < m → x (a + i) = x (b + i)) →
      dl m x a - dl m x b = (-1) ^ m * (x (a + m) - x (b + m)) := by
    intro m a b h
    rw [dl_eq_sum, dl_eq_sum, sum_range_succ, sum_range_succ, sum_congr rfl fun i hi => by
      rw [Nat.cast_id, h i (mem_range.mp hi)]]
    simp only [Nat.cast_id, Nat.choose_self, Nat.cast_one]; ring
  have r := hx n k hk
  have r' := hx n' k hk
  simp only [Nat.cast_id] at r r'
  have t1 := top k (n + q) (n' + q) fun i hi => by
    simpa only [add_assoc] using eq (q + i) (by omega)
  have t2 := top (q + k) n n' eq
  have t3 : dl k x n = dl k x n' := by
    have := top k n n' fun i hi => eq i (by omega)
    rwa [eq k (by omega), sub_self, mul_zero, sub_eq_zero] at this
  have t4 : x n = x n' := eq 0 (by omega)
  rw [add_assoc, add_assoc] at t1
  rw [← t3, ← t4] at r'
  have key : (-1) ^ k * x n - dl k x n + (-1) ^ (q + k) * wittRow K q k = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hxx)
    linear_combination r - r' - x n * t1 - wittRow K q k * t2
  have s : ((-1 : K) ^ (q + k)) * (-1) ^ (q + k) = 1 := by rw [← mul_pow]; simp
  have mz : ∀ (m : ℕ) (t : K), t ∈ Submodule.span ℤ (Set.range x) →
      (-1) ^ m * t ∈ Submodule.span ℤ (Set.range x) := fun m t ht => by
    rcases neg_one_pow_eq_or K m with h | h <;> rw [h]
    · simpa using ht
    · simpa using neg_mem ht
  have : wittRow K q k = (-1) ^ (q + k) * (dl k x n - (-1) ^ k * x n) := by
    linear_combination (-1) ^ (q + k) * key - wittRow K q k * s
  rw [this]
  exact mz _ _ (sub_mem (dl_mem_span k n) (mz _ _ (Submodule.subset_span ⟨n, rfl⟩)))

end Action
