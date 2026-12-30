import Chain.Tail

/-! # S2: a chain with finitely many values is eventually constant -/

set_option linter.unusedSectionVars false

namespace Chain
open Filter Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- Finite range. -/
def FR {α : Type*} (f : ℕ → α) : Prop := (Set.range f).Finite

lemma FR.op₂ {α β γ : Type*} {f : ℕ → α} {g : ℕ → β} (hf : FR f) (hg : FR g) (F : α → β → γ) :
    FR (fun k => F (f k) (g k)) :=
  (hf.image2 F hg).subset (by rintro _ ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, _, ⟨k, rfl⟩, rfl⟩)

lemma FR.comp {α : Type*} {f : ℕ → α} (hf : FR f) (φ : ℕ → ℕ) : FR (fun k => f (φ k)) :=
  hf.subset (by rintro _ ⟨k, rfl⟩; exact ⟨_, rfl⟩)

lemma FR.map {α β : Type*} {f : ℕ → α} (hf : FR f) (F : α → β) : FR (fun k => F (f k)) := by
  have := hf.image F
  rwa [← Set.range_comp] at this

/-- Finitely many nonzero quadratics have finitely many integer roots. -/
lemma quad_zero {α β γ : ℕ → K} (hα : FR α) (hβ : FR β) (hγ : FR γ)
    (h : ∀ᶠ k : ℕ in atTop, α k * (k : K) ^ 2 + β k * k + γ k = 0) :
    ∀ᶠ k in atTop, α k = 0 ∧ β k = 0 ∧ γ k = 0 := by
  have hτ : FR (fun k => (α k, β k, γ k)) := hα.op₂ (hβ.op₂ hγ Prod.mk) Prod.mk
  have : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Set.range (fun k => (α k, β k, γ k)),
      C t.1 * X ^ 2 + C t.2.1 * X + C t.2.2 ≠ (0 : K[X]) →
      (C t.1 * X ^ 2 + C t.2.1 * X + C t.2.2).eval (k : K) ≠ 0 := by
    rw [eventually_all_finite hτ]
    intro t _
    by_cases h0 : C t.1 * X ^ 2 + C t.2.1 * X + C t.2.2 = (0 : K[X])
    · exact Eventually.of_forall fun k hk => absurd h0 hk
    · filter_upwards [ev_ne h0] with k hk _ using hk
  filter_upwards [h, this] with k h1 h2
  have h3 := h2 _ ⟨k, rfl⟩
  by_contra hne
  refine h3 (fun h0 => hne ⟨?_, ?_, ?_⟩) (by simpa using h1)
  · simpa [coeff_X, coeff_C] using congrArg (fun p : K[X] => p.coeff 2) h0
  · simpa [coeff_X, coeff_C] using congrArg (fun p : K[X] => p.coeff 1) h0
  · simpa [coeff_X, coeff_C] using congrArg (fun p : K[X] => p.coeff 0) h0

lemma ev_const {f : ℕ → K} (h : ∀ᶠ k in atTop, f (k + 1) = f k) : ∃ c, ∀ᶠ k in atTop, f k = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨f N, eventually_atTop.mpr ⟨N, fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hN n hn, ih]⟩⟩

/-- An eventually affine sequence with finitely many values is eventually constant. -/
lemma affine_const {f : ℕ → K} (hf : FR f) {e : K} (h : ∀ᶠ k in atTop, f (k + 1) - f k = e) :
    ∃ c, ∀ᶠ k in atTop, f k = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 : ∀ k, N ≤ k → f k = f N + ((k : K) - N) * e := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => ring
    | succ n hn ih => have := hN n hn; push_cast; linear_combination this + ih
  have h2 := quad_zero (α := fun _ => 0) (β := fun _ => e) (γ := fun k => f N - N * e - f k)
    (Set.finite_range_const) (Set.finite_range_const) (hf.map _)
    (eventually_atTop.mpr ⟨N, fun k hk => by rw [h1 k hk]; ring⟩)
  refine ⟨f N, ?_⟩
  filter_upwards [h2, eventually_ge_atTop N] with k hk hk'
  rw [h1 k hk', hk.2.1]; ring

/-! ### Periodic rows -/

/-- `|λ| = |1-λ| = 1` read algebraically. -/
lemma root_six {l : K} {M : ℕ} (hM : M ≠ 0) (h1 : l ^ M = 1) (h2 : (1 - l) ^ M = 1) :
    l ^ 2 - l + 1 = 0 := by
  have hint : IsIntegral ℚ l := ⟨X ^ M - 1, monic_X_pow_sub_C (1 : ℚ) hM, by simp [h1]⟩
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {l}) :=
    IntermediateField.isAlgebraic_adjoin_simple hint
  let φ : IntermediateField.adjoin ℚ {l} →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let g := IntermediateField.AdjoinSimple.gen ℚ l
  have hg : (g : K) = l := IntermediateField.AdjoinSimple.coe_gen ℚ l
  have g1 : g ^ M = 1 := by apply Subtype.ext; push_cast; rw [hg, h1]
  have g2 : (1 - g) ^ M = 1 := by apply Subtype.ext; push_cast; rw [hg, h2]
  have hone : ∀ z : ℂ, z ^ M = 1 → ‖z‖ = 1 := fun z hz =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) hM).mp (by rw [← norm_pow, hz, norm_one])
  have n1 : ‖φ g‖ = 1 := hone _ (by rw [← map_pow, g1, map_one])
  have n2 : ‖1 - φ g‖ = 1 :=
    hone _ (by rw [← map_one φ, ← map_sub, ← map_pow, g2, map_one])
  have c1 : φ g * (starRingEnd ℂ) (φ g) = 1 := by rw [Complex.mul_conj']; simp [n1]
  have c2 : (1 - φ g) * (starRingEnd ℂ) (1 - φ g) = 1 := by rw [Complex.mul_conj']; simp [n2]
  have c3 : φ g ^ 2 - φ g + 1 = 0 := by
    rw [map_sub, map_one] at c2
    linear_combination (-φ g) * c2 + (φ g - 1) * c1 + 0 * c1
  have c4 : φ (g ^ 2 - g + 1) = 0 := by simpa using c3
  have c5 : g ^ 2 - g + 1 = 0 := (map_eq_zero φ).mp c4
  rw [← hg]
  exact_mod_cast congrArg Subtype.val c5

/-- The shift operator. -/
def shiftE : Module.End K (ℕ → K) := LinearMap.funLeft K K (· + 1)

lemma shiftE_pow (m : ℕ) (y : ℕ → K) (n : ℕ) : ((shiftE ^ m : Module.End K (ℕ → K)) y) n = y (n + m) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ((shiftE ^ m : Module.End K (ℕ → K)) y) (n + 1) = _
    rw [ih]; congr 1; ring

lemma one_sub_shiftE_pow (m : ℕ) (y : ℕ → K) : ((1 - shiftE) ^ m : Module.End K (ℕ → K)) y = dl m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    funext n; rw [dl_succ]; rfl

lemma ann_mul {p : K[X]} {y : ℕ → K} (h : aeval (shiftE : Module.End K (ℕ → K)) p y = 0)
    (r : K[X]) : aeval (shiftE : Module.End K (ℕ → K)) (p * r) y = 0 := by
  rw [mul_comm, map_mul, mul_apply_eq_comp, h, map_zero]

lemma dvd_six [IsAlgClosed K] {g : K[X]} {M N : ℕ} (hM : M ≠ 0) (hgW : g ∣ X ^ M - 1)
    (hgV : g ∣ (1 - X) ^ N * ((1 - X) ^ M - 1)) : g ∣ (1 - X) * (X ^ 2 - X + 1) := by
  have hW0 : (X ^ M - 1 : K[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hM) 1
  have hg0 : g ≠ 0 := fun h0 => hW0 (zero_dvd_iff.mp (h0 ▸ hgW))
  have hh0 : ((1 - X) * (X ^ 2 - X + 1) : K[X]) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hsep : (X ^ M - 1 : K[X]).Separable :=
    separable_X_pow_sub_C (1 : K) (by exact_mod_cast hM) one_ne_zero
  have hnd : g.roots.Nodup := nodup_roots (hsep.of_dvd hgW)
  have hs : g.roots ≤ ((1 - X) * (X ^ 2 - X + 1) : K[X]).roots := by
    rw [Multiset.le_iff_subset hnd]
    intro l hl
    rw [mem_roots hg0] at hl
    rw [mem_roots hh0]
    have e1 : l ^ M = 1 := by
      have := hl.dvd hgW
      simpa [sub_eq_zero] using this
    have e2 := hl.dvd hgV
    by_cases hl1 : 1 - l = 0
    · simp [hl1]
    · have : (1 - l) ^ M = 1 := by simpa [hl1, sub_eq_zero] using e2
      simp [root_six hM e1 this]
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hh0 g.roots).mpr hs
  rw [(IsAlgClosed.splits g).eq_prod_roots]
  have hu : IsUnit (C g.leadingCoeff) := isUnit_C.mpr (leadingCoeff_ne_zero.mpr hg0).isUnit
  exact hu.mul_left_dvd.mpr hd

lemma periodic_rec [IsAlgClosed K] {y : ℕ → K} {M N : ℕ} (hM : M ≠ 0) (h1 : ∀ n, y (n + M) = y n)
    (h2 : ∀ n, dl (N + M) y n = dl N y n) :
    ∀ n, dl 1 y (n + 2) = dl 1 y (n + 1) - dl 1 y n := by
  classical
  have hWy : aeval (shiftE : Module.End K (ℕ → K)) (X ^ M - 1 : K[X]) y = 0 := by
    funext n
    simp [shiftE_pow, h1]
  have hVy : aeval (shiftE : Module.End K (ℕ → K))
      ((1 - X) ^ N * ((1 - X) ^ M - 1) : K[X]) y = 0 := by
    have : ((1 - X) ^ N * ((1 - X) ^ M - 1) : K[X]) = (1 - X) ^ (N + M) - (1 - X) ^ N := by ring
    rw [this]
    funext n
    simp [one_sub_shiftE_pow, h2]
  have hgy : aeval (shiftE : Module.End K (ℕ → K)) (EuclideanDomain.gcd (X ^ M - 1 : K[X])
      ((1 - X) ^ N * ((1 - X) ^ M - 1))) y = 0 := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, map_add, LinearMap.add_apply, ann_mul hWy, ann_mul hVy,
      add_zero]
  obtain ⟨p, hp⟩ := dvd_six (N := N) hM
    (EuclideanDomain.gcd_dvd_left (X ^ M - 1 : K[X]) ((1 - X) ^ N * ((1 - X) ^ M - 1)))
    (EuclideanDomain.gcd_dvd_right _ _)
  have hhy := ann_mul hgy p
  rw [← hp] at hhy
  intro n
  have h3 := congrFun hhy n
  have : ((1 - X) * (X ^ 2 - X + 1) : K[X]) = 1 - X - X + X ^ 2 + X ^ 2 - X ^ 3 := by ring
  rw [this] at h3
  have h4 : y n - y (n + 1) - y (n + 1) + y (n + 2) + y (n + 2) - y (n + 3) = 0 := by
    have hX : (shiftE : Module.End K (ℕ → K)) y n = y (n + 1) := rfl
    simpa only [map_sub, map_add, map_one, map_pow, aeval_X, LinearMap.sub_apply,
      LinearMap.add_apply, Pi.sub_apply, Pi.add_apply, shiftE_pow, hX, Pi.zero_apply,
      one_apply_eq_self] using h3
  simp only [dl_one, add_assoc]
  norm_num
  linear_combination h4

/-- Case (i): an eventually periodic chain is eventually constant. -/
lemma periodic_const [IsAlgClosed K] {q : ℕ} {b : ℕ → K} (hb : IsChain q b) {M N : ℕ} (hM : M ≠ 0)
    (h : ∀ n, N ≤ n → b (n + M) = b n) : ∃ c, ∀ᶠ n in atTop, b n = c := by
  set y : ℕ → K := fun n => b (n + N) with hy
  have dy : ∀ k n, dl k y n = dl k b (n + N) := fun k n => dl_shift k b N n
  have h1 : ∀ n, y (n + M) = y n := fun n => by
    simp only [hy]; rw [← h (n + N) (by omega)]; congr 1; ring
  have h2 : ∀ n, dl (N + M) y n = dl N y n := by
    intro n
    rw [dy, dy, hb.skew, hb.skew N]
    congr 1
    rw [← dl_shift (n + N) b M N]
    exact dl_congr _ _ fun i _ => h _ (by simp)
  have hrec := periodic_rec hM h1 h2
  set e : ℕ → K := fun n => dl 1 y (n + 1) with he
  have er : ∀ n, e (n + 2) = e (n + 1) - e n := fun n => hrec (n + 1)
  have hc : ∀ n, y n = (y 0 - e 0) + e n := by
    intro n
    induction n with
    | zero => ring
    | succ n ih =>
      have a := hrec n
      have a1 := dl_one y n
      have : e (n + 1) = e n - dl 1 y n := a
      rw [this]; linear_combination ih + a1
  have e3 : ∀ n, e (n + 3) = -e n := fun n => by
    have a := er (n + 1); have b := er n
    rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at a
    rw [a, b]; ring
  have d1 : ∀ n, dl 1 y n = e n - e (n + 1) := fun n => by rw [dl_one, hc n, hc (n + 1)]; ring
  have de : ∀ k n, dl (k + 1) y (n + 3) = -dl (k + 1) y n := by
    intro k n
    have a : ∀ n, dl (k + 1) y n = dl (k + 1) e n := fun n => by
      rw [show y = fun n => (y 0 - e 0) + e n from funext hc, dl_fadd, dl_const, zero_add]
    rw [a, a, ← dl_shift, show (fun i => e (i + 3)) = fun i => (-1) * e i from
      funext fun i => by rw [e3]; ring, dl_smul]; ring
  have Q : ∀ n, e n * e (n + q) - 2 * (e n * e (n + q + 1)) + e (n + 1) * e (n + q + 1) = 0 := by
    intro n
    have R := hb.rel.shift N
    have a := R n 1 le_rfl
    have b := R (n + 3) 1 le_rfl
    simp only [Nat.cast_id] at a b
    change y n * dl 1 y (n + q) - dl 1 y n * y (n + (q + 1)) + _ * dl (q + 1) y n = 0 at a
    change y (n + 3) * dl 1 y (n + 3 + q) - dl 1 y (n + 3) * y (n + 3 + (q + 1)) +
      _ * dl (q + 1) y (n + 3) = 0 at b
    rw [de q n, d1, d1, show n + 3 + q = n + q + 3 by ring,
      show n + 3 + (q + 1) = n + q + 1 + 3 by ring, show n + 3 + 1 = n + 1 + 3 by ring, show n + q + 3 + 1 = n + q + 1 + 3 by ring, hc (n + 3), hc (n + q + 1 + 3), e3, e3, e3, e3] at b
    rw [d1, d1, hc n, ← add_assoc, hc (n + q + 1)] at a
    have : (2 : K) ≠ 0 := two_ne_zero
    refine (mul_eq_zero.mp (?_ : (2 : K) * _ = 0)).resolve_left this
    linear_combination a + b
  have e2 := er 0
  have E : ∀ n k, e (n + 3 * k) = (-1) ^ k * e n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih => rw [show n + 3 * (k + 1) = n + 3 * k + 3 by ring, e3, ih]; ring
  have hs : ∀ k : ℕ, ((-1 : K) ^ k) ≠ 0 := fun k => pow_ne_zero _ (by simp)
  have hq : q = q % 3 + 3 * (q / 3) := (Nat.mod_add_div q 3).symm
  have Q' : ∀ n, e n * e (n + q % 3) - 2 * (e n * e (n + q % 3 + 1))
      + e (n + 1) * e (n + q % 3 + 1) = 0 := by
    intro n
    have a := Q n
    rw [hq, show n + (q % 3 + 3 * (q / 3)) + 1 = n + q % 3 + 1 + 3 * (q / 3) by ring,
      ← add_assoc, E, E] at a
    have hmm : (q % 3 + 3 * (q / 3)) % 3 = q % 3 := by omega
    refine (mul_eq_zero.mp (?_ : ((-1 : K) ^ (q / 3)) * _ = 0)).resolve_left (hs _)
    linear_combination a
  have q0 := Q' 0
  have q1 := Q' 1
  have e30 := e3 0
  have e31 := e3 1
  have hz : e 0 = 0 ∧ e 1 = 0 := by
    have hr : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize q % 3 = r at q0 q1 hr
    norm_num at q0 q1 e2 e30 e31
    interval_cases r <;> norm_num at q0 q1
    · rw [e2] at q1
      have hu : e 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination q1)
      rw [hu] at q0
      exact ⟨hu, pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination q0)⟩
    · rw [e2] at q0 q1
      rw [e30] at q1
      have hu : e 0 * (e 0 - 2 * e 1) = 0 := by linear_combination q0 - q1
      rcases mul_eq_zero.mp hu with hu | hu
      · rw [hu] at q0
        exact ⟨hu, pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination q0)⟩
      · have h0 : e 0 = 2 * e 1 := sub_eq_zero.mp hu
        have : (5 : K) * e 1 ^ 2 = 0 := by rw [h0] at q0; linear_combination q0
        have h1 : e 1 = 0 := by simpa using this
        exact ⟨by rw [h0, h1, mul_zero], h1⟩
    · rw [e2, e30] at q0
      rw [e30, e31, e2] at q1
      exact ⟨pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination q0),
        pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination q1)⟩
  have ez : ∀ n, e n = 0 ∧ e (n + 1) = 0 := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih => exact ⟨ih.2, by rw [show n + 1 + 1 = n + 2 from rfl, er, ih.1, ih.2, sub_zero]⟩
  refine ⟨y 0 - e 0, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  have := hc (n - N)
  rw [(ez (n - N)).1, add_zero] at this
  simp only [hy, Nat.sub_add_cancel hn] at this
  exact this

/-- If windows of some length determine the next symbol, the row is eventually periodic. -/
lemma periodic_of_window {b : ℕ → K} (hf : FR b) {L : ℕ}
    (h : ∀ m m', L ≤ m → L ≤ m' → (∀ i, 1 ≤ i → i ≤ L → b (m - i) = b (m' - i)) → b m = b m') :
    ∃ M N, M ≠ 0 ∧ ∀ n, N ≤ n → b (n + M) = b n := by
  have hw : (Set.range fun m : ℕ => fun i : Fin L => b (m + i)).Finite :=
    (Set.Finite.pi (fun _ : Fin L => hf)).subset (by rintro _ ⟨m, rfl⟩ i _; exact ⟨_, rfl⟩)
  obtain ⟨m, m', hlt, heq⟩ : ∃ m m' : ℕ, m < m' ∧
      (fun i : Fin L => b (m + i)) = fun i : Fin L => b (m' + i) := by
    by_contra hne
    push Not at hne
    refine Set.infinite_range_of_injective (f := fun m : ℕ => fun i : Fin L => b (m + i)) ?_ hw
    intro a c hac
    rcases lt_trichotomy a c with h | h | h
    · exact absurd hac (hne _ _ h)
    · exact h
    · exact absurd hac.symm (hne _ _ h)
  have key : ∀ n, b (m + n) = b (m' + n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < L
      · exact congrFun heq ⟨n, hn⟩
      · refine h _ _ (by omega) (by omega) fun i h1 h2 => ?_
        rw [Nat.add_sub_assoc (by omega), Nat.add_sub_assoc (by omega)]
        exact ih _ (by omega)
  refine ⟨m' - m, m, by omega, fun n hn => ?_⟩
  rw [show n + (m' - m) = m' + (n - m) by omega, ← key]
  congr 1; omega

/-! ### Two modules that branch at one index -/

lemma dl_supp1 {w : ℕ → K} (h : ∀ i, 1 ≤ i → w i = 0) (k : ℕ) : dl k w 0 = w 0 := by
  have hz : ∀ k n, 1 ≤ n → dl k w n = 0 := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => intro n hn; rw [dl_succ, ih n hn, ih _ (by omega), sub_zero]
  induction k with
  | zero => rfl
  | succ k ih => rw [dl_succ, ih, hz k _ (by omega), sub_zero]

lemma dl_supp2 {w : ℕ → K} (h : ∀ i, 2 ≤ i → w i = 0) (k : ℕ) : dl k w 0 = w 0 - k * w 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := dl_supp1 (w := fun i => w (i + 1)) (fun i hi => h _ (by omega)) k
    rw [dl_shift] at this
    rw [dl_succ, ih, this]; push_cast; ring

lemma dl_supp3 {w : ℕ → K} (h : ∀ i, 3 ≤ i → w i = 0) (k : ℕ) :
    dl k w 0 = w 0 - k * w 1 + (k : K) * (k - 1) / 2 * w 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := dl_supp2 (w := fun i => w (i + 1)) (fun i hi => h _ (by omega)) k
    rw [dl_shift] at this
    rw [dl_succ, ih, this]; push_cast; ring

lemma dl_rev (x : ℤ → K) (m : ℤ) (k : ℕ) :
    dl k x (m - k) = (-1) ^ k * dl k (fun i : ℕ => x (m - i)) 0 := by
  have key : ∀ (k n : ℕ), dl k (fun i : ℕ => x (m - i)) n = (-1) ^ k * dl k x (m - n - k) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      rw [dl_succ, ih, ih, dl_succ,
        show m - ((n + 1 : ℕ) : ℤ) - k = m - n - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show m - (n : ℤ) - ((k + 1 : ℕ) : ℤ) + 1 = m - n - k by push_cast; ring]
      ring
  rw [key, ← mul_assoc, ← mul_pow]; simp

lemma branch {q : ℕ} (hq : 2 ≤ q) {b : ℕ → K} (hbf : FR b) {x x' : ℤ → K} (hx : Rel q b x)
    (hx' : Rel q b x') (hneg : ∀ n : ℤ, n < 0 → x' n = x n) (h0 : x' 0 ≠ x 0)
    (hxf : FR fun i : ℕ => x (2 - q - i)) : ∃ c, ∀ᶠ n in atTop, b n = c := by
  set v : ℕ → K := fun i => x (2 - q - i) with hv
  set δ : ℤ → K := fun n => x' n - x n with hδ
  have dn : ∀ n : ℤ, n < 0 → δ n = 0 := fun n hn => by simp only [hδ, hneg n hn, sub_self]
  have d0 : δ 0 ≠ 0 := sub_ne_zero.mpr h0
  have x'e : ∀ n, x' n = x n + δ n := fun n => by simp only [hδ]; ring
  have dx' : ∀ k n, dl k x' n = dl k x n + dl k δ n := fun k n => by
    rw [show x' = fun n => x n + δ n from funext x'e, dl_fadd]
  -- differences of `δ` near its first index
  have dd : ∀ (N : ℕ) (k : ℕ), N ≤ 2 → dl k δ ((N : ℤ) - k) = (-1) ^ k *
      (δ N - k * δ ((N : ℤ) - 1) + (k : K) * (k - 1) / 2 * δ ((N : ℤ) - 2)) := by
    intro N k hN
    rw [dl_rev, dl_supp3 fun i hi => dn _ (by omega)]
    simp
  -- differences of `x` in terms of `v`
  have dv : ∀ (N k : ℕ), N ≤ 2 → dl k x ((N : ℤ) - q - k) = (-1) ^ k * dl k v (2 - N) := by
    intro N k hN
    rw [dl_rev]
    congr 1
    have := dl_shift k v (2 - N) 0
    rw [zero_add] at this
    rw [← this]
    congr 1
    funext i
    simp only [hv]
    congr 1
    push_cast [Nat.cast_sub hN]; ring
  have xv : ∀ (N k : ℕ), N ≤ 2 → x ((N : ℤ) - q - k) = v (k + 2 - N) := by
    intro N k hN
    simp only [hv]; congr 1
    push_cast [Nat.cast_sub (show N ≤ k + 2 by omega)]; ring
  have sg : ∀ k : ℕ, ((-1 : K) ^ k) * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; simp
  set B : ℕ → K := fun k => (-1) ^ q * b k with hB
  -- the subtracted relation at `n = N - q - k`
  have E : ∀ (N k : ℕ), N ≤ 2 → 1 ≤ k →
      v (k + 2 - N) * (δ N - k * δ ((N : ℤ) - 1) + (k : K) * (k - 1) / 2 * δ ((N : ℤ) - 2))
      - (dl k v (2 - N) * δ N + δ ((N : ℤ) - q) * x' N)
      + B k * (δ N - (q + k) * δ ((N : ℤ) - 1)
        + ((q : K) + k) * (q + k - 1) / 2 * δ ((N : ℤ) - 2)) = 0 := by
    intro N k hN hk
    have r := hx ((N : ℤ) - q - k) k hk
    have r' := hx' ((N : ℤ) - q - k) k hk
    have i1 : (N : ℤ) - q - k + q = N - k := by ring
    have i2 : (N : ℤ) - q - k + ((q + k : ℕ) : ℤ) = N := by push_cast; ring
    have i3 : (N : ℤ) - q - k = N - ((q + k : ℕ) : ℤ) := by push_cast; ring
    have zz : δ ((N : ℤ) - q - k) = 0 := dn _ (by omega)
    have z1 : dl k δ ((N : ℤ) - q - k) = (-1) ^ k * δ ((N : ℤ) - q) := by
      rw [dl_rev, dl_supp1 fun i hi => dn _ (by omega)]; simp
    have t1 := dd N k hN
    have t2 := dd N (q + k) hN
    rw [← i3] at t2
    have t3 := dv N k hN
    have t4 := xv N k hN
    rw [i1, i2] at r r'
    rw [dx', dx', dx', x'e ((N : ℤ) - q - k), zz, z1, t1, t2, t3, t4] at r'
    rw [t3, t4] at r
    rw [x'e N] at r'
    have := sg k
    rw [pow_add] at r'
    push_cast at r'
    simp only [hB]
    rw [x'e N]
    linear_combination ((-1) ^ k) * (r' - r) +
      (-(v (k + 2 - N) * (δ N - k * δ ((N : ℤ) - 1) + (k : K) * (k - 1) / 2 * δ ((N : ℤ) - 2))
      - (dl k v (2 - N) * δ N + δ ((N : ℤ) - q) * (x N + δ N))
      + (-1) ^ q * b k * (δ N - (q + k) * δ ((N : ℤ) - 1)
        + ((q : K) + k) * (q + k - 1) / 2 * δ ((N : ℤ) - 2)))) * this
  have hBf : FR B := hbf.map _
  -- it is enough to control `B`
  suffices h : ∃ c, ∀ᶠ n in atTop, B n = c by
    obtain ⟨c, hc⟩ := h
    refine ⟨(-1) ^ q * c, ?_⟩
    filter_upwards [hc] with n hn
    rw [← hn]; simp only [hB]; rw [← mul_assoc, sg, one_mul]
  have E0 : ∀ k, 1 ≤ k → dl k v 2 = v (k + 2) + B k := by
    intro k hk
    have := E 0 k (by norm_num) hk
    rw [dn (((0 : ℕ) : ℤ) - q) (by push_cast; omega), dn (((0 : ℕ) : ℤ) - 1) (by norm_num),
      dn (((0 : ℕ) : ℤ) - 2) (by norm_num)] at this
    simp only [Nat.cast_zero, Nat.sub_zero] at this
    refine mul_right_cancel₀ d0 ?_
    linear_combination -this
  have E1 : ∀ k, 1 ≤ k → v (k + 1) * (δ 1 - k * δ 0) - dl k v 1 * δ 1
      + B k * (δ 1 - (q + k) * δ 0) = 0 := by
    intro k hk
    have := E 1 k (by norm_num) hk
    rw [dn (((1 : ℕ) : ℤ) - q) (by push_cast; omega), dn (((1 : ℕ) : ℤ) - 2) (by norm_num)] at this
    rw [show k + 2 - 1 = k + 1 by omega] at this
    norm_num at this
    linear_combination this
  set ε : K := δ (2 - q) * x' 2 with hε
  have E2 : ∀ k, 1 ≤ k → v k * (δ 2 - k * δ 1 + (k : K) * (k - 1) / 2 * δ 0)
      - (dl k v 0 * δ 2 + ε)
      + B k * (δ 2 - (q + k) * δ 1 + ((q : K) + k) * (q + k - 1) / 2 * δ 0) = 0 := by
    intro k hk
    have := E 2 k (by norm_num) hk
    rw [show k + 2 - 2 = k by omega] at this
    norm_num at this
    linear_combination this
  have P1 : ∀ k, dl (k + 1) v 1 = dl k v 1 - dl k v 2 := fun k => dl_succ k v 1
  have P0 : ∀ k, dl (k + 1) v 0 = dl k v 0 - dl k v 1 := fun k => dl_succ k v 0
  -- first consequence: `a k = u k + B k` is eventually constant
  set a : ℕ → K := fun k => v (k + 1) + B k with ha
  have haf : FR a := (hxf.comp (· + 1)).op₂ hBf (· + ·)
  have F : ∀ k : ℕ, 1 ≤ k → (k : K) * (δ 0 * (a (k + 1) - a k)) = -(δ 0 * a (k + 1)) +
      δ 1 * (a (k + 1) - a k + (v (k + 2) + B k)) - q * δ 0 * (B (k + 1) - B k) := by
    intro k hk
    have e1 := E1 k hk
    have e2 := E1 (k + 1) (by omega)
    rw [P1, E0 k hk] at e2
    push_cast at e2
    simp only [ha]
    rw [show k + 1 + 1 = k + 2 from rfl] at e2 ⊢
    linear_combination e1 - e2
  have hda : FR fun k => δ 0 * (a (k + 1) - a k) := ((haf.comp (· + 1)).op₂ haf (· - ·)).map _
  have hvf2 : FR fun k => v (k + 2) + B k := (hxf.comp (· + 2)).op₂ hBf (· + ·)
  have hdB : FR fun k => B (k + 1) - B k := (hBf.comp (· + 1)).op₂ hBf (· - ·)
  have hrhs : FR fun k => -(-(δ 0 * a (k + 1)) +
      δ 1 * (a (k + 1) - a k + (v (k + 2) + B k)) - q * δ 0 * (B (k + 1) - B k)) :=
    (((haf.comp (· + 1)).op₂ (((haf.comp (· + 1)).op₂ haf (· - ·)).op₂ hvf2 (· + ·))
      (fun s t => -(δ 0 * s) + δ 1 * t)).op₂ hdB (fun s t => -(s - q * δ 0 * t)))
  have z := quad_zero (α := fun _ => 0) Set.finite_range_const hda hrhs (by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have := F k hk
    linear_combination this)
  obtain ⟨c, hc⟩ := ev_const (f := a) (by
    filter_upwards [z] with k hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hk.2.1).resolve_left d0))
  have hc' : ∀ᶠ k in atTop, a (k + 1) = c := (tendsto_add_atTop_nat 1).eventually hc
  have G : ∀ᶠ k in atTop, (δ 1 + q * δ 0) * (B (k + 1) - B k) = (δ 1 - δ 0) * c := by
    filter_upwards [z, hc, hc'] with k h1 h2 h3
    have h4 := h1.2.2
    have h5 : v (k + 2) = c - B (k + 1) := by rw [← h3]; simp only [ha]; ring
    rw [h2, h3, h5] at h4
    linear_combination h4
  by_cases hr : δ 1 + q * δ 0 = 0
  · -- the second-order case
    have hd1 : δ 1 = -(q * δ 0) := eq_neg_of_add_eq_zero_left hr
    have hc0 : c = 0 := by
      obtain ⟨k, hk⟩ := G.exists
      rw [hr, hd1, zero_mul] at hk
      have hqn : (1 + (q : K)) * δ 0 ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : 1 + q ≠ 0)) d0
      exact (mul_eq_zero.mp (show ((1 + (q : K)) * δ 0) * c = 0 by linear_combination hk)).resolve_left hqn
    have hq0 : (q : K) * δ 0 ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) d0
    have hv1 : ∀ᶠ k in atTop, v (k + 1) = -B k := by
      filter_upwards [hc] with k hk
      rw [hc0] at hk; exact eq_neg_of_add_eq_zero_left hk
    have hP : ∀ᶠ k in atTop, dl k v 1 = B k := by
      filter_upwards [hv1, eventually_ge_atTop 1] with k hk h1
      have := E1 k h1
      rw [hk, hd1] at this
      exact mul_left_cancel₀ hq0 (by linear_combination this)
    have hD : ∀ᶠ k in atTop, B (k + 1 + 1) - 2 * B (k + 1) + B k = 0 := by
      have hs2 : FR fun k => B (k + 1 + 1) - 2 * B (k + 1) + B k :=
        ((hBf.comp (· + 1 + 1)).op₂ (hBf.comp (· + 1)) (fun s t => s - 2 * t)).op₂ hBf (· + ·)
      have ht : FR fun k => (B k, B (k + 1), B (k + 1 + 1)) :=
        hBf.op₂ ((hBf.comp (· + 1)).op₂ (hBf.comp (· + 1 + 1)) Prod.mk) Prod.mk
      -- relation at `k+2` minus relation at `k+1`
      have := quad_zero (α := fun k => δ 0 / 2 * (B (k + 1 + 1) - 2 * B (k + 1) + B k))
        (β := fun k => (fun t : K × K × K =>
          t.2.2 * (δ 0 / 2 * (2 * q + 3) - δ 1) - t.2.1 * (δ 0 / 2 * (2 * q + 4) - 2 * δ 1)
            + t.1 * (δ 0 / 2 - δ 1)) (B k, B (k + 1), B (k + 1 + 1)))
        (γ := fun k => (fun t : K × K × K =>
          t.2.2 * (δ 2 - (q + 2) * δ 1 + (q + 2) * (q + 1) / 2 * δ 0)
            - t.2.1 * (2 * δ 2 - (q + 3) * δ 1 + (1 + (q + 1) * q / 2) * δ 0)
            + t.1 * (δ 2 - δ 1) + t.2.1 * δ 2) (B k, B (k + 1), B (k + 1 + 1)))
        (hs2.map _)
        (ht.map (fun t : K × K × K =>
          t.2.2 * (δ 0 / 2 * (2 * q + 3) - δ 1) - t.2.1 * (δ 0 / 2 * (2 * q + 4) - 2 * δ 1)
            + t.1 * (δ 0 / 2 - δ 1)))
        (ht.map (fun t : K × K × K =>
          t.2.2 * (δ 2 - (q + 2) * δ 1 + (q + 2) * (q + 1) / 2 * δ 0)
            - t.2.1 * (2 * δ 2 - (q + 3) * δ 1 + (1 + (q + 1) * q / 2) * δ 0)
            + t.1 * (δ 2 - δ 1) + t.2.1 * δ 2)) (by
        filter_upwards [hv1, (tendsto_add_atTop_nat 1).eventually hv1,
          (tendsto_add_atTop_nat 1).eventually hP] with k h1 h2 h3
        have e1 := E2 (k + 1) (by omega)
        have e2 := E2 (k + 1 + 1) (by omega)
        rw [P0, h2, h3] at e2
        rw [h1] at e1
        push_cast at e1 e2
        linear_combination e2 - e1)
      filter_upwards [this] with k hk
      have h2 : δ 0 / 2 ≠ 0 := div_ne_zero d0 two_ne_zero
      exact (mul_eq_zero.mp hk.1).resolve_left h2
    obtain ⟨g, hg⟩ := ev_const (f := fun k => B (k + 1) - B k) (by
      filter_upwards [hD] with k hk
      linear_combination hk)
    exact affine_const hBf hg
  · exact affine_const hBf (e := (δ 1 - δ 0) * c / (δ 1 + q * δ 0)) (by
      filter_upwards [G] with k hk
      rw [eq_div_iff hr, ← hk]; ring)

/-! ### Limits of translates -/

lemma dl_match {x : ℤ → K} {b : ℕ → K} {n : ℤ} {N : ℕ} (k : ℕ)
    (h : ∀ i : ℕ, i ≤ k → x (n + i) = b (N + i)) : dl k x n = dl k b N := by
  induction k generalizing n N with
  | zero => simpa using h 0 le_rfl
  | succ k ih =>
    rw [dl_succ, dl_succ, ih fun i hi => h i (by omega), ih fun i hi => ?_]
    have := h (i + 1) (by omega)
    push_cast at this
    rw [add_assoc, add_comm 1 (i : ℤ), this]; congr 1; ring

lemma rel_limit {q : ℕ} {b : ℕ → K} (hb : Rel q b b) {U : Filter ℕ} [U.NeBot] {m : ℕ → ℕ}
    (hm : Tendsto m U atTop) {x : ℤ → K} (hx : ∀ n, ∀ᶠ r in U, x n = b ((m r : ℤ) + n).toNat) :
    Rel q b x := by
  intro n k hk
  have h1 : ∀ᶠ r in U, ∀ i ∈ Finset.range (q + k + 1), x (n + i) = b ((m r : ℤ) + (n + i)).toNat :=
    (Finset.eventually_all _).mpr fun i _ => hx _
  obtain ⟨r, h1, h2⟩ := (h1.and (hm.eventually_ge_atTop n.natAbs)).exists
  set N := ((m r : ℤ) + n).toNat with hN
  have hN' : (N : ℤ) = m r + n := Int.toNat_of_nonneg (by omega)
  have key : ∀ i : ℕ, i ≤ q + k → x (n + i) = b (N + i) := fun i hi => by
    rw [h1 i (Finset.mem_range.mpr (by omega))]; congr 1; omega
  have r0 := hb N k hk
  simp only [Nat.cast_id] at r0
  have a0 := key 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at a0
  rw [a0, key (q + k) le_rfl, dl_match k fun i hi => key i (by omega),
    dl_match (q + k) key, dl_match (N := N + q) k fun i hi => ?_]
  · exact r0
  · have := key (q + i) (by omega)
    push_cast at this
    rw [add_assoc, this, add_assoc]

lemma exists_limit {b : ℕ → K} (hf : FR b) (U : Ultrafilter ℕ) (m : ℕ → ℕ) :
    ∃ x : ℤ → K, (∀ n, ∀ᶠ r in (U : Filter ℕ), x n = b ((m r : ℤ) + n).toNat) ∧
      ∀ n, x n ∈ Set.range b := by
  have : ∀ n : ℤ, ∃ s ∈ Set.range b, ∀ᶠ r in (U : Filter ℕ), s = b ((m r : ℤ) + n).toNat := by
    intro n
    by_contra hne
    push Not at hne
    have h2 : ∀ᶠ r in (U : Filter ℕ), ∀ s ∈ Set.range b, ¬ s = b ((m r : ℤ) + n).toNat :=
      (eventually_all_finite hf).mpr fun s hs => hne s hs
    obtain ⟨r, hr⟩ := h2.exists
    exact hr _ ⟨_, rfl⟩ rfl
  choose x h1 h2 using this
  exact ⟨x, h2, h1⟩

/-- S2. -/
theorem eventually_const_of_finite [IsAlgClosed K] {q : ℕ} {b : ℕ → K} (hq : 2 ≤ q)
    (hb : IsChain q b) (hf : (Set.range b).Finite) : ∃ c, ∀ᶠ j in atTop, b j = c := by
  by_cases hw : ∃ L, ∀ m m', L ≤ m → L ≤ m' →
      (∀ i, 1 ≤ i → i ≤ L → b (m - i) = b (m' - i)) → b m = b m'
  · obtain ⟨L, hL⟩ := hw
    obtain ⟨M, N, hM, h⟩ := periodic_of_window hf hL
    exact periodic_const hb hM h
  push Not at hw
  choose m m' h1 h2 h3 h4 using hw
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨x, hx, hxr⟩ := exists_limit hf U m
  obtain ⟨x', hx', -⟩ := exists_limit hf U m'
  have t : Tendsto m U atTop := (tendsto_atTop_mono h1 tendsto_id).mono_left hU
  have t' : Tendsto m' U atTop := (tendsto_atTop_mono h2 tendsto_id).mono_left hU
  refine branch hq hf (rel_limit hb.rel t hx) (rel_limit hb.rel t' hx') ?_ ?_
    (hf.subset (by rintro _ ⟨i, rfl⟩; exact hxr _))
  · intro n hn
    obtain ⟨r, a, b', c⟩ := ((hx n).and ((hx' n).and
      ((eventually_ge_atTop n.natAbs).filter_mono hU))).exists
    rw [a, b']
    have := h3 r n.natAbs (by omega) c
    have g1 := h1 r
    have g2 := h2 r
    rw [show ((m r : ℤ) + n).toNat = m r - n.natAbs by omega,
      show ((m' r : ℤ) + n).toNat = m' r - n.natAbs by omega, this]
  · obtain ⟨r, a, b'⟩ := ((hx 0).and (hx' 0)).exists
    rw [a, b']
    simpa using (h4 r).symm

end Chain
