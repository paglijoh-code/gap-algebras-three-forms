import Action.Unbounded
import Action.Extend

/-! # Bilateral sequences with a transcendental entry -/

set_option linter.unusedSectionVars false

namespace Action
open Chain Finset Filter IsLocalRing

/-- Constant differences over a ray, with `c (n+q) = c n + e`, force a constant. -/
lemma const_of_steps {k : Type*} [Field k] [CharZero k] {q : ℕ} (hq : 2 ≤ q) {c : ℕ → k}
    (hc : Rel q (wittRow k q) c) {e : k} (he : ∀ n, c (n + q) - c n = e) : ∀ n, c n = c 0 := by
  by_cases e0 : e = 0
  · exact fun n => const_of_periodic hq (by omega : q ≠ 0) hc (N := 0)
      (fun n _ => by have := he n; rw [e0] at this; exact sub_eq_zero.mp this) n (Nat.zero_le n)
  have : NeZero q := ⟨by omega⟩
  have hm : ∀ m n, c (n + m * q) - c n = m * e := by
    intro m n
    induction m with
    | zero => simp
    | succ m ih =>
      have := he (n + m * q)
      rw [show n + m * q + q = n + (m + 1) * q by ring] at this
      push_cast; linear_combination this + ih
  have p1 : ∀ n, dl 1 c (n + q) = dl 1 c n := fun n => by
    have a := he n
    have b := he (n + 1)
    rw [show n + 1 + q = n + q + 1 by ring] at b
    rw [dl_one, dl_one]; linear_combination a - b
  have p1' : ∀ n i, dl 1 c (n + q * i) = dl 1 c n := fun n i => by
    induction i with
    | zero => simp
    | succ i ih => rw [← ih, ← p1 (n + q * i)]; congr 1; ring
  let y : ZMod q → k := fun z => dl 1 c z.val
  have hy : ∀ m : ℕ, y m = dl 1 c m := fun m => by
    change dl 1 c (m : ZMod q).val = _
    rw [ZMod.val_natCast, ← p1' (m % q) (m / q), Nat.mod_add_div]
  have hd : ∀ j n : ℕ, dl j y n = dl (j + 1) c n := by
    intro j
    induction j with
    | zero => intro n; rw [zero_add]; exact hy n
    | succ j ih =>
      intro n
      have := ih (n + 1)
      push_cast at this
      rw [dl_succ, dl_succ (j + 1), ih, this]
  have rel : ∀ m, 1 ≤ m → ∀ n, wittRow k q (m * q) * dl (q + m * q) c n =
      (m + 1) * e * dl (m * q) c n := by
    intro m h1 n
    have r := hc n (m * q) (Nat.mul_pos h1 (by omega))
    simp only [Nat.cast_id] at r
    have per : dl (m * q) c (n + q) = dl (m * q) c n := by
      obtain ⟨j, hj⟩ : ∃ j, m * q = j + 1 := ⟨m * q - 1, by have := Nat.mul_pos h1 (by omega : 0 < q); omega⟩
      rw [hj, ← hd, ← hd]; push_cast; simp
    have h := hm (m + 1) n
    rw [show n + (m + 1) * q = n + (q + m * q) by ring] at h
    push_cast at h
    rw [per] at r
    linear_combination r + dl (m * q) c n * h
  have fin : ∀ z, y z = y 0 := by
    refine cyc q y LinearMap.id (κ := fun j => (j + 1) * q - 2)
      (β := fun j => wittRow k q ((j + 1) * q) / ((j + 1 + 1) * e))
      (infinite_range (φ := fun j => j + 1) (tendsto_add_atTop_nat 1)
        (P := Polynomial.C e * (Polynomial.X + 1) *
          rf (Polynomial.C (q : k) * Polynomial.X + Polynomial.C ((q : k) - 1)) q)
        (Q := Polynomial.C (rf (q : k) q * q) * Polynomial.X) (z := -1) (by simp) ?_ fun j => ?_)
      fun j n => ?_
    · have a := D_ne (K := k) hq
      have b : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [a, b]
    · have w := witt_mul (K := k) (q := q) (by omega) ((j + 1) * q) (Nat.mul_pos (by omega) (by omega))
      have nz : ((j : k) + 1 + 1) ≠ 0 := by exact_mod_cast (by omega : j + 1 + 1 ≠ 0)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, eval_rf]
      push_cast at w ⊢
      rw [show ((j : k) + 1) * q + q - 1 = q * (j + 1) + (q - 1) by ring] at w
      generalize rf ((q : k) * (j + 1) + (q - 1)) q = R at w ⊢
      field_simp
      linear_combination w
    · rw [← ZMod.natCast_zmod_val n]
      generalize n.val = n
      have g : q ≤ (j + 1) * q := Nat.le_mul_of_pos_left _ (by omega)
      have r := rel (j + 1) (by omega) n
      have nz : ((j : k) + 1 + 1) ≠ 0 := by exact_mod_cast (by omega : j + 1 + 1 ≠ 0)
      rw [LinearMap.id_apply, hd, hd, show (j + 1) * q - 2 + 1 + 1 = (j + 1) * q by omega,
        show q + ((j + 1) * q - 2 + 1) + 1 = q + (j + 1) * q by omega]
      push_cast at r
      field_simp
      linear_combination -r
  have d1 : ∀ n, dl 1 c n = dl 1 c 0 := fun n => by
    rw [← hy, fin, ← Nat.cast_zero, hy]
  have lin : ∀ n, c n = c 0 - n * dl 1 c 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => have := d1 n; rw [dl_one] at this; push_cast; linear_combination ih - this
  have d2 : ∀ j n, dl (j + 2) c n = 0 := fun j => by
    induction j with
    | zero => intro n; rw [zero_add, show 2 = 1 + 1 from rfl, dl_succ, d1, d1 (n + 1), sub_self]
    | succ j ih => intro n; rw [show j + 1 + 2 = j + 2 + 1 by ring, dl_succ, ih, ih, sub_self]
  have r := hc 0 1 le_rfl
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.cast_id, zero_add] at r
  rw [d1, show p + 1 + 1 = p + 2 by ring, d2, mul_zero, add_zero, lin (p + 2)] at r
  have : dl 1 c 0 * dl 1 c 0 * (p + 2) = 0 := by push_cast at r; linear_combination r
  have g0 : dl 1 c 0 = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact mul_self_eq_zero.mp h
    · exact absurd h (by exact_mod_cast (by omega : p + 2 ≠ 0))
  intro n; rw [lin, g0, mul_zero, sub_zero]

lemma witt_algebraMap {k F : Type*} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    (q : ℕ) : (wittRow F q) = fun j => algebraMap k F (wittRow k q j) :=
  funext fun j => (witt_map j).symm

/-- **Steps 5 and 6.** -/
theorem bilateral {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [IsAlgClosed F]
    [CharZero F] [Algebra k F] {q : ℕ} (hq : 2 ≤ q) {x : ℤ → F} (hx : Rel q (wittRow F q) x)
    (halg : ∀ y : F, IsAlgebraic (Algebra.adjoin k {x 0}) y) (ht : Transcendental k (x 0))
    (h01 : x 0 ≠ x 1) : Form q x := by
  by_contra hF
  obtain ⟨B, hB⟩ := bounded hq hx hF halg ht
  obtain ⟨N, hN⟩ : ∃ N : ℕ, B + 4 * q < N :=
    ⟨B.toNat + 4 * q + 1, by have := Int.self_le_toNat B; push_cast; omega⟩
  have flat : ∀ A : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ A) →
      ∀ n : ℤ, N ≤ n → x n ∉ A → Flat A x := by
    intro A hA n hn hp
    by_contra hfl
    obtain ⟨f, T, h1, h2, C, hC⟩ := alt_IP hq hx hF hA ⟨n, hp⟩ hfl
    have := hB A T h2
    have := le_abs_self f
    exact hp (hC n (by omega)).1
  have fval : ∀ (A : ValuationSubring F), Flat A x → ∀ n, A.valuation (x n) = A.valuation (x 0) := by
    intro A h n
    have h0 := ne_zero_of_not_mem h.1
    have := (v_div_lt h0).mp (show A.valuation ((x n - x 0) / x 0) < 1 by
      rw [sub_div, div_self h0]; exact h.2 n)
    rw [← A.valuation.map_add_eq_of_lt_left this]; congr 1; ring
  -- all differences along the ray are constants
  have hd : ∀ m : ℤ, N ≤ m → ∃ c, algebraMap k F c = x m - x (m + 1) := by
    intro m hm
    refine mem_range_of_algebraic fun htr => ?_
    have hr := hx.ray m
    rw [witt_algebraMap (k := k)] at hr
    refine no_flat_ray hq (wittRow k q) _ hr (by rw [dl_one]; simpa using htr) fun A hA ⟨n, hn⟩ => ?_
    have h := flat A hA (m + n) (by omega) hn
    have h0 := ne_zero_of_not_mem h.1
    have hmA : x m ∉ A := by rw [not_mem_iff, fval A h]; exact not_mem_iff.mp h.1
    have hm0 := ne_zero_of_not_mem hmA
    refine ⟨by simpa using hmA, fun i => ?_⟩
    have e : x (m + i) / x (m + (0 : ℕ)) - 1 = (x (m + i) - x m) / x m := by
      rw [Nat.cast_zero, add_zero, sub_div, div_self hm0]
    change A.valuation (x (m + i) / x (m + (0 : ℕ)) - 1) < 1
    rw [e, v_div_lt hm0, fval A h, ← v_div_lt h0,
      show (x (m + i) - x m) / x 0 = (x (m + i) / x 0 - 1) - (x m / x 0 - 1) by ring]
    exact (A.valuation.map_sub _ _).trans_lt (max_lt (h.2 _) (h.2 _))
  choose! d hd using hd
  let c : ℕ → k := fun n => -∑ i ∈ range n, d (N + i)
  have hc : ∀ n : ℕ, x (N + n) = x N + algebraMap k F (c n) := by
    intro n
    induction n with
    | zero => simp [c]
    | succ n ih =>
      have := hd (N + n) (by omega)
      have e : c (n + 1) = c n - d (N + n) := by simp only [c, sum_range_succ]; ring
      rw [e, map_sub, this, Nat.cast_succ, ← add_assoc]; linear_combination ih
  by_cases htN : Transcendental k (x N)
  · -- the ray has constant differences and a transcendental entry
    have lin : ∀ a b : k, x N * algebraMap k F a + algebraMap k F b = 0 → a = 0 ∧ b = 0 := by
      intro a b h
      have a0 : a = 0 := by
        by_contra a0
        refine htN ⟨Polynomial.C a * Polynomial.X + Polynomial.C b, fun h0 => a0 ?_, ?_⟩
        · simpa using congrArg (fun p : Polynomial k => p.coeff 1) h0
        · simp; linear_combination h
      refine ⟨a0, ?_⟩
      rw [a0, map_zero, mul_zero, zero_add] at h
      exact (map_eq_zero _).mp h
    have dc : ∀ j, 1 ≤ j → ∀ n, dl j (fun i : ℕ => x (N + i)) n = algebraMap k F (dl j c n) := by
      intro j hj n
      rw [show (fun i : ℕ => x (N + i)) = fun i => x N + algebraMap k F (c i) from funext hc,
        ← dl_map]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [dl_add, dl_add]
      congr 1; funext i; rw [dl_one, dl_one]; ring
    have key : ∀ n j, 1 ≤ j → dl j c (n + q) - dl j c n = 0 ∧
        c n * dl j c (n + q) - dl j c n * c (n + (q + j)) + wittRow k q j * dl (q + j) c n = 0 := by
      intro n j hj
      have r := hx.ray N n j hj
      simp only [Nat.cast_id] at r
      rw [dc j hj, dc j hj, dc (q + j) (by omega), hc, hc, ← witt_map (K := k)] at r
      apply lin
      simp only [map_sub, map_add, map_mul]
      linear_combination r
    have hcr : Rel q (wittRow k q) c := fun n j hj => by
      simpa only [Nat.cast_id] using (key n j hj).2
    have he : ∀ n, c (n + q) - c n = c (0 + q) - c 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        have := (key n 1 le_rfl).1
        rw [dl_one, dl_one] at this
        rw [← ih, show n + 1 + q = n + q + 1 by ring]; linear_combination -this
    have cc := const_of_steps hq hcr he
    have r0 := hx.ray 0
    have all := const_of_eventually hq r0 (c := x N) N fun n hn => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := hc i
      rw [cc i, show c 0 = 0 by simp [c], map_zero, add_zero] at this
      rw [zero_add, Nat.cast_add]; exact this
    have a := all 0
    have b := all 1
    simp only [Nat.cast_zero, Nat.cast_one, zero_add] at a b
    exact h01 (a.trans b.symm)
  · -- the ray consists of constants
    obtain ⟨cN, hcN⟩ := mem_range_of_algebraic htN
    have hcst : ∀ n : ℕ, x (N + n) = algebraMap k F (cN + c n) := fun n => by
      rw [hc, map_add, hcN]
    obtain ⟨A, hA, hp⟩ := exists_place (x 0) ht
    have hfl : ¬ Flat A x := fun h => by
      have := fval A h N
      have h1 := not_mem_iff.mp h.1
      rw [← this, ← hcN] at h1
      exact absurd (mem_iff.mp (hA cN)) (not_le.mpr h1)
    obtain ⟨f, T, -, -, C, hC⟩ := alt_IP hq hx hF hA ⟨0, hp⟩ hfl
    have := charZero_residue A hA
    -- a ray to the right of both bounds
    let M : ℕ := (f + 3 * q).toNat + N
    have hM : f + 3 * q ≤ M := by have := Int.self_le_toNat (f + 3 * q); push_cast [M]; omega
    have hNM : N ≤ M := by simp only [M]; omega
    let z : ℤ := M + 1 - q - f
    have hz : ∀ n : ℕ, (z : k) + n ≠ 0 := fun n => by
      have : z + n ≠ 0 := by simp only [z]; omega
      exact_mod_cast this
    let g : ℕ → k := fun n => cN + c (M - N + n)
    have hg : ∀ n : ℕ, x (M + n) = algebraMap k F (g n) := fun n => by
      rw [← hcst]; congr 1; push_cast [Nat.cast_sub hNM]; ring
    have hr : ∀ n : ℕ, resHom A hA (g n * rf ((z : k) + n) q) =
        rf (q : ResidueField A) q * (M + n) + C := fun n => by
      have := (hC (M + n) (by omega)).2
      rw [map_mul, resHom_apply, ← hg, map_rf (resHom A hA)]
      push_cast at this
      rw [← this]; congr 2
      rw [map_add, map_intCast, map_natCast]; simp only [z]; push_cast; ring
    refine hF (form_of_ray hq hx M (z := algebraMap k F z)
      (C := algebraMap k F (g 0 * rf ((z : k) + (0 : ℕ)) q)) fun n => ⟨?_, ?_⟩)
    · rw [← map_natCast (algebraMap k F), ← map_add]
      exact (map_ne_zero _).mpr (hz n)
    · have e : g n * rf ((z : k) + n) q = rf (q : k) q * n + g 0 * rf ((z : k) + (0 : ℕ)) q := by
        apply (resHom A hA).injective
        rw [map_add, hr, hr, map_mul, map_rf (resHom A hA), map_natCast, map_natCast]
        push_cast; ring
      rw [hg, ← map_natCast (algebraMap k F) n, ← map_add, ← map_natCast (algebraMap k F) q,
        ← map_rf (algebraMap k F), ← map_rf (algebraMap k F), ← map_mul, ← map_mul, ← map_add, e]

end Action
