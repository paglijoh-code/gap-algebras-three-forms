import Action.Descent

/-! # The Witt actions on a ray -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter

universe u

/-- The only coincidences among the density sequences. -/
theorem coincidence {k : Type*} [Field k] [CharZero k] {q : ℕ} (hq : 2 ≤ q) {a l a' l' : k} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → a + n ≠ 0 ∧ a' + n ≠ 0 ∧ X q (a + n) l = X q (a' + n) l') :
    (a = a' ∧ l = l') ∨ (a' = a + 1 ∧ l = 0 ∧ l' = 1) ∨ (a = a' + 1 ∧ l' = 0 ∧ l = 1) := by
  have hD := D_ne (K := k) hq
  have hq1 := qsub_ne (K := k) hq
  -- the cross-multiplied identity holds everywhere
  have key : ∀ z : k, (a + z + (q - 1) * l) * rf (a' + z) q =
      (a' + z + (q - 1) * l') * rf (a + z) q := by
    have e := Chain.poly_ext (F := k)
      (P := (Polynomial.C (a + (q - 1) * l) + Polynomial.X) * rf (Polynomial.C a' + Polynomial.X) q)
      (Q := (Polynomial.C (a' + (q - 1) * l') + Polynomial.X) * rf (Polynomial.C a + Polynomial.X) q)
      ((eventually_ge_atTop N).mono fun n hn => by
        have r1 : rf (a + n) q ≠ 0 := rf_ne_of (fun i => by
          have := (h (n + i) (by omega)).1; push_cast at this; rwa [← add_assoc] at this) q
        have r2 : rf (a' + n) q ≠ 0 := rf_ne_of (fun i => by
          have := (h (n + i) (by omega)).2.1; push_cast at this; rwa [← add_assoc] at this) q
        have e := (h n hn).2.2
        rw [X, X, div_eq_div_iff r1 r2] at e
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
          eval_rf]
        apply mul_left_cancel₀ hD
        linear_combination e)
    intro z
    have := congrArg (Polynomial.eval z) e
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      eval_rf] at this
    linear_combination this
  have zero : ∀ z : k, rf z q = 0 → ∃ i : ℕ, i < q ∧ z = -i := fun z hz => by
    obtain ⟨i, hi, e⟩ := prod_eq_zero_iff.mp hz
    exact ⟨i, mem_range.mp hi, eq_neg_of_add_eq_zero_left e⟩
  have rz : ∀ i : ℕ, i < q → rf (-(i : k)) q = 0 := fun i hi =>
    prod_eq_zero (mem_range.mpr hi) (neg_add_cancel _)
  -- one of the two orders
  have side : ∀ {a l a' l' : k}, (∀ z : k, (a + z + (q - 1) * l) * rf (a' + z) q =
      (a' + z + (q - 1) * l') * rf (a + z) q) → l = 0 → a ≠ a' → a' = a + 1 ∧ l' = 1 := by
    intro a l a' l' key hl hne
    subst hl
    have q0 : ((q - 1 : ℕ) : k) = q - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    -- in terms of the difference
    have K : ∀ y : k, (y + (a - a')) * rf y q = (y + (q - 1) * l') * rf (y + (a - a')) q := fun y => by
      have := key (y - a')
      rw [mul_zero, add_zero, show a' + (y - a') = y by ring, show a + (y - a') = y + (a - a') by ring]
        at this
      exact this
    have dne : a - a' ≠ 0 := sub_ne_zero.mpr hne
    generalize hdd : a - a' = d at K dne
    have r0 : rf (0 : k) q = 0 := by simpa using rz 0 (by omega)
    have low : ∀ m : ℕ, 1 ≤ m → rf (-(m : k) - ((q - 1 : ℕ) : k)) q ≠ 0 := fun m hm h0 => by
      obtain ⟨i, hi, e⟩ := zero _ h0
      have : ((m + (q - 1) : ℕ) : k) = i := by push_cast; linear_combination -e
      have := Nat.cast_injective this
      omega
    obtain ⟨i, hi, e⟩ : ∃ i : ℕ, i < q ∧ d = -i := by
      have k0 := K 0
      rw [r0, mul_zero, zero_add, zero_add] at k0
      rcases mul_eq_zero.mp k0.symm with h | h
      · exfalso
        have l0 := (mul_eq_zero.mp h).resolve_left hq1
        subst l0
        have nz : (-((q - 1 : ℕ) : k)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
        have k1 := K (-((q - 1 : ℕ) : k))
        rw [rz _ (by omega), mul_zero, mul_zero, add_zero] at k1
        obtain ⟨i, hi, e⟩ := zero _ ((mul_eq_zero.mp k1.symm).resolve_left nz)
        have dm : d = ((q - 1 - i : ℕ) : k) := by
          rw [Nat.cast_sub (by omega : i ≤ q - 1)]; linear_combination e
        have hm : 1 ≤ q - 1 - i := by
          by_contra h0
          exact dne (by rw [dm, show q - 1 - i = 0 by omega, Nat.cast_zero])
        have k2 := K (-d - ((q - 1 : ℕ) : k))
        rw [show -d - ((q - 1 : ℕ) : k) + d = -((q - 1 : ℕ) : k) by ring, rz _ (by omega), mul_zero] at k2
        have := (mul_eq_zero.mp k2).resolve_left nz
        rw [dm] at this
        exact low _ hm this
      · exact zero _ h
    have i1 : 1 ≤ i := by
      by_contra h0
      exact dne (by rw [e, show i = 0 by omega]; simp)
    have l1 : l' = 1 := by
      have k1 := K (-((q - 1 : ℕ) : k))
      rw [rz _ (by omega), mul_zero, e, show -((q - 1 : ℕ) : k) + -(i : k) = -i - ((q - 1 : ℕ) : k) by ring]
        at k1
      have := (mul_eq_zero.mp k1.symm).resolve_right (low i i1)
      rw [q0] at this
      exact mul_left_cancel₀ hq1 (by linear_combination this)
    refine ⟨?_, l1⟩
    have k2 := K 1
    have e1 : 1 + d = -((i - 1 : ℕ) : k) := by rw [Nat.cast_sub i1, e]; push_cast; ring
    rw [e1, rz _ (by omega), mul_zero] at k2
    have : rf (1 : k) q ≠ 0 := rf_ne_of (fun i => by exact_mod_cast (by omega : 1 + i ≠ 0)) q
    have := (mul_eq_zero.mp k2).resolve_right this
    linear_combination -hdd - e1 - this
  by_cases hd : a = a'
  · subst hd
    refine Or.inl ⟨rfl, ?_⟩
    have r1 : rf (a + N) q ≠ 0 := rf_ne_of (fun i => by
      have := (h (N + i) (by omega)).1; push_cast at this; rwa [← add_assoc] at this) q
    have := mul_right_cancel₀ r1 (key N)
    exact mul_left_cancel₀ hq1 (by linear_combination this)
  · by_cases hl : l = 0
    · obtain ⟨h1, h2⟩ := side key hl hd
      exact Or.inr (Or.inl ⟨h1, hl, h2⟩)
    · by_cases hl' : l' = 0
      · obtain ⟨h1, h2⟩ := side (fun z => (key z).symm) hl' (Ne.symm hd)
        exact Or.inr (Or.inr ⟨h1, hl', h2⟩)
      · exfalso
        have r0 : rf (0 : k) q = 0 := by simpa using rz 0 (by omega)
        have k1 := key (-a')
        have k2 := key (-a)
        rw [add_neg_cancel, r0, mul_zero, zero_add] at k1
        rw [add_neg_cancel, r0, mul_zero, zero_add] at k2
        obtain ⟨i, _, e1⟩ := zero _ ((mul_eq_zero.mp k1.symm).resolve_left (mul_ne_zero hq1 hl'))
        obtain ⟨j, _, e2⟩ := zero _ ((mul_eq_zero.mp k2).resolve_left (mul_ne_zero hq1 hl))
        have : ((i + j : ℕ) : k) = 0 := by push_cast; linear_combination e1 + e2
        have := Nat.cast_eq_zero.mp this
        rw [show i = 0 by omega, Nat.cast_zero, neg_zero] at e1
        exact hd (by linear_combination e1)

/-- A nonconstant action has infinitely many values that differ from the next one. -/
lemma exists_positions {K : Type*} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) {x : ℕ → K}
    (hx : Rel q (wittRow K q) x) (hc : ¬ ∀ n, x n = x 0) :
    ∃ m : ℕ → ℕ, (Function.Injective fun r => x (m r)) ∧ ∀ r, x (m r) ≠ x (m r + 1) := by
  have hinf : (Set.range x).Infinite := fun h => hc (const_of_finite hq hx h)
  have hV : Set.range x ⊆ x '' {n | x n ≠ x (n + 1)} := by
    rintro _ ⟨n, rfl⟩
    by_contra hno
    have run : ∀ i, x (n + i) = x n := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        by_contra h
        exact hno ⟨n + i, fun e => h (by rw [← ih]; exact e.symm), ih⟩
    have := const_of_eventually hq hx n (c := x n) fun j hj => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj; exact run i
    exact hc fun j => (this j).trans (this 0).symm
  let g := (hinf.mono hV).natEmbedding
  choose m hm using fun r => (g r).2
  exact ⟨m, fun r s h => g.injective (Subtype.ext (by rw [← (hm r).2, ← (hm s).2]; exact h)),
    fun r => (hm r).1⟩

/-- **Step 7** over an algebraically closed field. -/
theorem eventually_density {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {q : ℕ} (hq : 2 ≤ q)
    {x : ℕ → k} (hx : Rel q (wittRow k q) x) (hc : ¬ ∀ n, x n = x 0) :
    ∃ (a l : k) (N : ℕ), ∀ n : ℕ, N ≤ n → a + n ≠ 0 ∧ x n = X q (a + n) l := by
  obtain ⟨m, hinj, hne⟩ := exists_positions hq hx hc
  have hmi : Function.Injective m := fun r s h => hinj (by simp only [h])
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  have ht : Tendsto m U atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hmi.tendsto_cofinite.mono_left hU
  let E := Germ (U : Filter ℕ) k
  let φ : (ℕ → k) →+* E := Germ.coeRingHom _
  let _ : Algebra k E := (φ.comp (Pi.constRingHom ℕ k)).toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsAlgClosed E := germ_closed U
  have hφ : ∀ f : ℕ → k, φ f = 0 ↔ ∀ᶠ r in (U : Filter ℕ), f r = 0 := fun f => Germ.coe_eq
  have surj : ∀ z : E, ∃ f, φ f = z := fun z => by
    induction z using Germ.inductionOn with | _ f => exact ⟨f, rfl⟩
  have cast : ∀ n : ℤ, (n : E) = φ (fun _ => (n : k)) := fun n => by
    rw [← map_intCast φ n]; rfl
  have lim : ∀ m : ℕ → ℕ, Tendsto m U atTop →
      Rel q (wittRow E q) (fun n : ℤ => φ fun r => x ((m r : ℤ) + n).toNat) := fun m hm => by
    rw [witt_algebraMap (k := k)]; exact limit_rel U hx hm
  -- the first limit
  let y : ℤ → E := fun n => φ fun r => x ((m r : ℤ) + n).toNat
  have hy := lim m ht
  have y0 : y 0 = φ fun r => x (m r) := by
    simp only [y]; congr 1
  have y1 : y 1 = φ fun r => x (m r + 1) := by
    rfl
  have htr : Transcendental k (y 0) := by
    by_contra h
    obtain ⟨c, h⟩ := mem_range_of_algebraic h
    rw [y0] at h
    have h : φ (fun r => x (m r) - c) = 0 := by
      have : (fun r => x (m r) - c) = (fun r => x (m r)) - fun _ => c := rfl
      rw [this, map_sub, ← h]; exact sub_self _
    rw [hφ] at h
    have hfin : {r : ℕ | x (m r) - c = 0}.Finite :=
      Set.Subsingleton.finite fun r hr s hs => hinj ((sub_eq_zero.mp hr).trans (sub_eq_zero.mp hs).symm)
    obtain ⟨r, h1, h2⟩ := (h.and (hU hfin.compl_mem_cofinite)).exists
    exact h2 h1
  have h01 : y 0 ≠ y 1 := fun h => by
    rw [y0, y1, ← sub_eq_zero, ← map_sub, hφ] at h
    obtain ⟨r, h⟩ := h.exists
    exact hne r (sub_eq_zero.mp h)
  obtain ⟨L, _, _, _, _, hL, halg⟩ := exists_base htr
  obtain ⟨a', l', hF⟩ := bilateral (k := L) hq hy halg hL h01
  obtain ⟨a, rfl⟩ := surj a'
  obtain ⟨l, rfl⟩ := surj l'
  have good : ∀ j : ℕ, ∀ᶠ r in (U : Filter ℕ), Fits q (x (m r + j)) (a r + j) (l r) := fun j => by
    have h1 : Fits q (y j) (φ a + ((j : ℤ) : E)) (φ l) := by
      rw [show y j = _ from (hF j).2]
      exact fits_X fun i => by
        have := (hF (j + i)).1; push_cast at this ⊢; rwa [← add_assoc] at this
    rw [cast, ← map_add] at h1
    refine ((fits_germ U).mp h1).mono fun r hr => ?_
    have e : ((m r : ℤ) + (j : ℤ)).toNat = m r + j := by omega
    simpa [e] using hr
  by_cases hall : ∃ r, ∀ j : ℕ, Fits q (x (m r + j)) (a r + j) (l r)
  · obtain ⟨r, hr⟩ := hall
    refine ⟨a r - (m r : k), l r, m r, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e : a r - m r + ((m r + j : ℕ) : k) = a r + j := by push_cast; ring
    rw [e]
    refine ⟨fun h => (hr j).1 (prod_eq_zero (mem_range.mpr (by omega : 0 < q)) ?_), (hr j).eq⟩
    simpa using h
  · -- the second limit, at the first failure
    exfalso
    classical
    push Not at hall
    let d : ℕ → ℕ := fun r => Nat.find (hall r)
    have hd : ∀ r, ¬ Fits q (x (m r + d r)) (a r + d r) (l r) := fun r => Nat.find_spec (hall r)
    have hd' : ∀ r j, j < d r → Fits q (x (m r + j)) (a r + j) (l r) := fun r j hj =>
      not_not.mp (Nat.find_min (hall r) hj)
    have dt : ∀ N, ∀ᶠ r in (U : Filter ℕ), N < d r := fun N => by
      refine ((eventually_all_finset (range (N + 1))).mpr fun j _ => good j).mono fun r hr => ?_
      by_contra h
      exact hd r (hr (d r) (mem_range.mpr (by omega)))
    have mt : Tendsto (fun r => m r + d r) U atTop := tendsto_atTop_mono (fun r => Nat.le_add_right _ _) ht
    let v : ℤ → E := fun n => φ fun r => x (((m r + d r : ℕ) : ℤ) + n).toNat
    have hv : Rel q (wittRow E q) v := lim _ mt
    let c : E := φ fun r => a r + d r
    have neg : ∀ n : ℕ, Fits q (v (-(n + 1 : ℕ))) (c + ((-(n + 1 : ℕ) : ℤ) : E)) (φ l) := fun n => by
      rw [cast, ← map_add]
      refine (fits_germ U).mpr ((dt (n + 1)).mono fun r hr => ?_)
      have h := hd' r (d r - (n + 1)) (by omega)
      have e : (((m r + d r : ℕ) : ℤ) + (-(n + 1 : ℕ) : ℤ)).toNat = m r + (d r - (n + 1)) := by omega
      rw [e]
      convert h using 1
      simp only [Pi.add_apply]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hq1 := qsub_ne (K := E) hq
    have hvF : Form q v := by
      refine form_rev hq (form_of_ray hq hv.reverse 1 (z := 1 - q - c + 1)
        (C := rf (q : E) q * (1 - q - c + 1 + (q - 1) * (1 - φ l))) fun n => ?_)
      have h := neg n
      have r := rf_neg' (-(c + ((-(n + 1 : ℕ) : ℤ) : E))) q
      rw [neg_neg, show -(c + ((-(n + 1 : ℕ) : ℤ) : E)) + 1 - q = 1 - q - c + 1 + n by push_cast; ring] at r
      have h1 := h.1
      have h2 := h.2
      rw [r] at h1 h2
      have h3 := right_ne_zero_of_mul h1
      have s : ((-1 : E) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
      refine ⟨fun h0 => h3 (prod_eq_zero (mem_range.mpr (by omega : 0 < q)) (by simpa using h0)), ?_⟩
      have e : (-(1 + (n : ℤ))) = (-(n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e]
      push_cast at h2 ⊢
      linear_combination -h2
    obtain ⟨t, w, hw⟩ := hvF
    have h0 := fits_zero hq hw neg
    obtain ⟨r, hr⟩ := ((fits_germ U).mp h0).exists
    have e : (((m r + d r : ℕ) : ℤ) + 0).toNat = m r + d r := by omega
    simp only [e] at hr
    exact hd r hr

/-- **The Witt actions.** -/
theorem witt_classification {K : Type u} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) {x : ℕ → K}
    (hx : Rel q (wittRow K q) x) : (∀ n, x n = x 0) ∨ ∃ a l : K, Good q x a l := by
  by_cases hc : ∀ n, x n = x 0
  · exact Or.inl hc
  right
  let k := AlgebraicClosure K
  let ι : K →+* k := algebraMap K k
  have hy : Rel q (wittRow k q) (fun n => ι (x n)) := by
    intro n j hj
    have := congrArg ι (hx n j hj)
    rw [dl_map, dl_map, dl_map, ← witt_map (K := K)]
    simpa only [map_add, map_sub, map_mul, map_zero] using this
  obtain ⟨a, l, N, h⟩ := eventually_density hq hy fun h => hc fun n => ι.injective (h n)
  obtain ⟨t, l, l0, g⟩ := extend_ray hq hy h
  have mX : ∀ (σ : k ≃ₐ[K] k) (z w : k), σ (X q z w) = X q (σ z) (σ w) := fun σ z w => by
    have := map_rf (σ : k →+* k) z q
    have h2 := map_rf (σ : k →+* k) (q : k) q
    simp only [RingHom.coe_coe] at this h2
    simp only [X, map_div₀, map_mul, map_add, map_sub, map_natCast, map_one, this, h2]
  have fix : ∀ σ : k ≃ₐ[K] k, σ t = t ∧ σ l = l := fun σ => by
    rcases coincidence hq (a := t) (l := l) (a' := σ t) (l' := σ l) (N := 1) fun n hn =>
      ⟨g.ne n, fun h0 => g.ne n (σ.injective (by simpa using h0)), by
        rw [← g.eq n hn]
        have := congrArg σ (g.eq n hn)
        rw [mX, map_add, map_natCast] at this
        rw [← this]; exact (σ.commutes _).symm⟩ with h | h | h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact absurd h.2.1 l0
    · exact absurd (σ.injective (h.2.1.trans (map_zero σ).symm)) l0
  obtain ⟨t, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) t).mpr fun σ => (fix σ).1
  obtain ⟨l, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) l).mpr fun σ => (fix σ).2
  have mX' : ∀ z w : K, ι (X q z w) = X q (ι z) (ι w) := fun z w => by
    simp only [X, map_div₀, map_mul, map_add, map_sub, map_natCast, map_one, map_rf ι]
  refine ⟨t, l, fun n h => g.ne n ?_, fun n hn => ι.injective ?_, ?_⟩
  · have := congrArg ι h; simpa using this
  · rw [mX', map_add, map_natCast]; exact g.eq n hn
  · rcases g.zero with h | h | h
    · left; apply ι.injective; rw [mX']; exact h
    · right; left
      exact ⟨ι.injective (h.1.trans (map_one ι).symm), ι.injective (h.2.trans (map_one ι).symm)⟩
    · right; right
      exact ⟨ι.injective (h.1.trans (map_ofNat ι 2).symm), ι.injective (h.2.trans (map_ofNat ι 2).symm)⟩

end Action
