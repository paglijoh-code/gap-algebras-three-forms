import Threshold.Free
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A separated scalar system is a collinearity scheme (paper, sections 3.2 to 3.4). The points
are `H`, one per label, and four or five per operation, and `geometry` proves `Geometry r`. -/

open MvPolynomial

namespace Threshold.Geo

/-! ### Determinants -/

section Det
variable {A : Type} [CommRing A]

def det3 (x y z : Fin 3 → A) : A :=
  x 0 * (y 1 * z 2 - y 2 * z 1) - x 1 * (y 0 * z 2 - y 2 * z 0) + x 2 * (y 0 * z 1 - y 1 * z 0)

theorem det3_eq (x y z : Fin 3 → A) : (Matrix.of ![x, y, z]).det = det3 x y z := by
  rw [Matrix.det_fin_three]; simp [det3]; ring

variable {r : ℕ}

/-- All `3 × 3` minors vanish. -/
def Col (x y z : Fin r → A) : Prop :=
  ∀ ν : Fin 3 → Fin r, (Matrix.of fun i j ↦ ![x, y, z] i (ν j)).det = 0

theorem det_fun_eq_zero {x y z : Fin r → A} (h : Col x y z) (φ : Fin 3 → (Fin r → A) →ₗ[A] A) :
    (Matrix.of fun i j ↦ φ i (![x, y, z] j)).det = 0 := by
  let R : Fin r → Fin 3 → A := fun ρ j ↦ ![x, y, z] j ρ
  have e : (Matrix.of fun i j ↦ φ i (![x, y, z] j)) =
      fun i ↦ ∑ ρ, φ i (Pi.single ρ 1) • R ρ := by
    ext i j
    have := LinearMap.pi_apply_eq_sum_univ (φ i) (![x, y, z] j)
    rw [Matrix.of_apply, this, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    have hs : (fun k ↦ if ρ = k then (1 : A) else 0) = Pi.single ρ 1 := by
      ext k; simp [Pi.single_apply, eq_comm]
    rw [hs]; simp [R, mul_comm]
  rw [e]
  change Matrix.detRowAlternating.toMultilinearMap
    (fun i ↦ ∑ ρ, φ i (Pi.single ρ 1) • R ρ) = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  have : Matrix.detRowAlternating.toMultilinearMap (fun i ↦ R (ν i)) = 0 := by
    change (Matrix.of fun i j ↦ ![x, y, z] j (ν i)).det = 0
    rw [← Matrix.det_transpose]; exact h ν
  rw [this, smul_zero]

/-- A point on the line through two points with a unit minor is a combination of them. -/
theorem span2 {x y z : Fin r → A} (h : Col x y z) (φ ψ : (Fin r → A) →ₗ[A] A) {D : A}
    (hD : φ x * ψ y - φ y * ψ x = D) (u : IsUnit D) :
    z = (Ring.inverse D * (φ z * ψ y - φ y * ψ z)) • x +
      (Ring.inverse D * (φ x * ψ z - φ z * ψ x)) • y := by
  funext ρ
  have k := det_fun_eq_zero h ![φ, ψ, LinearMap.proj ρ]
  rw [Matrix.det_fin_three] at k
  simp at k
  have i := Ring.inverse_mul_cancel D u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination Ring.inverse D * k - z ρ * i - z ρ * Ring.inverse D * hD

/-- The combination of three vectors with the coefficients `c`. -/
def comb {ι : Type} (b : Fin 3 → ι → A) (c : Fin 3 → A) : ι → A := ∑ x, c x • b x

theorem comb_eq {ι : Type} (b : Fin 3 → ι → A) (c : Fin 3 → A) :
    comb b c = c 0 • b 0 + c 1 • b 1 + c 2 • b 2 := Fin.sum_univ_three _

/-- The minor of three combinations factors. -/
theorem minor_comb (b : Fin 3 → Fin r → A) (x y z : Fin 3 → A) (ν : Fin 3 → Fin r) :
    (Matrix.of fun i j ↦ ![comb b x, comb b y, comb b z] i (ν j)).det =
      det3 x y z * (Matrix.of fun i j ↦ b i (ν j)).det := by
  rw [← det3_eq, ← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, comb, Finset.sum_apply]

end Det

theorem map_det3 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x y z : Fin 3 → A) :
    φ (det3 x y z) = det3 (φ ∘ x) (φ ∘ y) (φ ∘ z) := by simp [det3]

section Field
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem li_of_det3 {x y z : Fin 3 → ℚ} (h : det3 x y z ≠ 0) :
    LinearIndependent ℚ ![x, y, z] := by
  have := Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of ![x, y, z])
    (by rwa [det3_eq])
  exact this

theorem li_comb {κ : Type} {b : Fin 3 → κ → ℚ} (hb : LinearIndependent ℚ b) {ι : Type}
    {c : ι → Fin 3 → ℚ} (hc : LinearIndependent ℚ c) :
    LinearIndependent ℚ fun i ↦ comb b (c i) := by
  have := hc.map' (Fintype.linearCombination ℚ b) (LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hb))
  exact this

theorem dep_of_det3 {κ : Type} (b : Fin 3 → κ → ℚ) {x y z : Fin 3 → ℚ} (h : det3 x y z = 0) :
    ¬ LinearIndependent ℚ ![comb b x, comb b y, comb b z] := by
  rw [← det3_eq, ← Matrix.exists_vecMul_eq_zero_iff] at h
  obtain ⟨a, ha, h⟩ := h
  intro li
  refine ha (funext fun i ↦ Fintype.linearIndependent_iff.mp li a ?_ i)
  have k : ∀ j, a 0 * x j + a 1 * y j + a 2 * z j = 0 := fun j ↦ by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun h j
  funext ρ
  simp [comb, Fin.sum_univ_three, Finset.sum_apply]
  linear_combination b 0 ρ * k 0 + b 1 ρ * k 1 + b 2 ρ * k 2

theorem col_of_dep {r : ℕ} {x y z : Fin r → ℚ} (h : ¬ LinearIndependent ℚ ![x, y, z]) :
    Col x y z := by
  intro ν
  by_contra hd
  refine h (LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ ν) ?_)
  exact Matrix.linearIndependent_rows_of_det_ne_zero hd

theorem exists_minor3 {r : ℕ} {b : Fin 3 → Fin r → ℚ} (hb : LinearIndependent ℚ b) :
    ∃ ν : Fin 3 → Fin r, (Matrix.of fun i j ↦ b i (ν j)).det ≠ 0 := by
  by_contra h
  push Not at h
  have e : ![b 0, b 1, b 2] = b := by ext i; fin_cases i <;> rfl
  have c : Col (b 0) (b 1) (b 2) := fun ν ↦ by rw [e]; exact h ν
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℚ b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hb))
  have k := det_fun_eq_zero c fun i ↦ (LinearMap.proj i).comp L
  have one : (Matrix.of fun i j ↦ ((LinearMap.proj i : (Fin 3 → ℚ) →ₗ[ℚ] ℚ).comp L)
      (![b 0, b 1, b 2] j)) = 1 := by
    ext i j
    have := LinearMap.congr_fun hL (Pi.single j 1)
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at this
    rw [e, Matrix.of_apply, LinearMap.comp_apply, this]
    simp [Matrix.one_apply, Pi.single_apply]
  rw [one, Matrix.det_one] at k
  exact one_ne_zero k

/-- A `2 × 2` minor. -/
def br {A : Type} [CommRing A] {r : ℕ} (x y : Fin r → A) (s : Fin r × Fin r) : A :=
  x s.1 * y s.2 - y s.1 * x s.2

theorem exists_br {r : ℕ} {x y : Fin r → ℚ} (h : LinearIndependent ℚ ![x, y]) :
    ∃ s, br x y s ≠ 0 := by
  by_contra k
  push Not at k
  rw [LinearIndependent.pair_iff] at h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hx
    push Not at hx
    have : x = 0 := funext hx
    exact one_ne_zero (h 1 0 (by simp [this])).1
  have := (h (y i) (-x i) (funext fun j ↦ by
    have := k (i, j)
    simp only [br] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this)).2
  exact hi (neg_eq_zero.mp this)

theorem li_three {κ : Type} (u : Fin 3 → κ → ℚ) {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k)
    (ik : i ≠ k) (n : κ) (hi : u i n ≠ 0) (hj : u j n = 0) (hk : u k n = 0)
    (h : LinearIndependent ℚ ![u j, u k]) : LinearIndependent ℚ u := by
  have inj : Function.Injective ![i, j, k] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  rw [← linearIndependent_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj))]
  have e : u ∘ (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)) =
      ![u i, u j, u k] := by
    funext a; fin_cases a <;> rfl
  have t : Matrix.vecTail ![u i, u j, u k] = ![u j, u k] := by
    funext a; fin_cases a <;> rfl
  rw [e, linearIndependent_finSucc]
  refine ⟨t ▸ h, fun m ↦ hi ?_⟩
  change u i ∈ Submodule.span ℚ (Set.range (Matrix.vecTail ![u i, u j, u k])) at m
  rw [t] at m
  have le : Submodule.span ℚ (Set.range ![u j, u k]) ≤ LinearMap.ker (LinearMap.proj n) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact hj
    · exact hk
  exact le m

/-- One linear map onto `ℚʳ` keeps finitely many short independent families independent. -/
theorem general_position {I κ : Type} [Fintype I] [Fintype κ] {r : ℕ} (c : I → ℕ)
    (hc : ∀ i, c i ≤ r) (u : ∀ i, Fin (c i) → κ → ℚ) (hu : ∀ i, LinearIndependent ℚ (u i)) :
    ∃ l : (κ → ℚ) →ₗ[ℚ] (Fin r → ℚ), ∀ i, LinearIndependent ℚ fun j ↦ l (u i j) := by
  classical
  let gen : Matrix (Fin r) κ (MvPolynomial (Fin r × κ) ℚ) := Matrix.of fun a b ↦ X (a, b)
  let p : I → MvPolynomial (Fin r × κ) ℚ := fun i ↦
    (Matrix.of fun a b : Fin (c i) ↦ ∑ k, gen (Fin.castLE (hc i) a) k * C (u i b k)).det
  have ev : ∀ (T : Fin r × κ → ℚ) i, eval T (p i) =
      (Matrix.of fun a b : Fin (c i) ↦ ∑ k, T (Fin.castLE (hc i) a, k) * u i b k).det := by
    intro T i
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [gen]
  have p0 : ∀ i, p i ≠ 0 := by
    intro i h
    obtain ⟨L, hL⟩ := (Fintype.linearCombination ℚ (u i)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr
        (linearIndependent_iff_injective_fintypeLinearCombination.mp (hu i)))
    let T : Fin r × κ → ℚ := fun q ↦
      if h : q.1.val < c i then L (Pi.single q.2 1) ⟨q.1.val, h⟩ else 0
    have one : (Matrix.of fun a b : Fin (c i) ↦ ∑ k, T (Fin.castLE (hc i) a, k) * u i b k) = 1 := by
      ext a b
      have h1 := LinearMap.congr_fun hL (Pi.single b 1)
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul] at h1
      have h2 := congrFun (LinearMap.pi_apply_eq_sum_univ L (u i b)) a
      rw [h1, Finset.sum_apply] at h2
      have h3 : (1 : Matrix (Fin (c i)) (Fin (c i)) ℚ) a b =
          (LinearMap.id (R := ℚ) (M := Fin (c i) → ℚ)) (Pi.single b 1) a := by
        simp [Matrix.one_apply, Pi.single_apply]
      rw [h3, h2, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs : (fun j ↦ if k = j then (1 : ℚ) else 0) = Pi.single k 1 := by
        ext j; simp [Pi.single_apply, eq_comm]
      rw [hs]
      simp [T, mul_comm]
    have := ev T i
    rw [h, map_zero, one, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨T, hT⟩ : ∃ T, eval T (∏ i, p i) ≠ 0 := by
    by_contra h
    push Not at h
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ p0 i)
      (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  refine ⟨Matrix.mulVecLin (Matrix.of fun a b ↦ T (a, b)), fun i ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hT
  have := hT i (Finset.mem_univ _)
  rw [ev] at this
  refine LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Fin.castLE (hc i))) ?_
  exact Matrix.linearIndependent_cols_of_det_ne_zero this

end Field

/-! ### Points and coordinates -/

abbrev Pt (N M : ℕ) := Unit ⊕ Fin (N + 2) ⊕ (Fin M × Fin 5)

variable {N M : ℕ}

abbrev hp : Pt N M := .inl ()
abbrev lab (a : Fin (N + 2)) : Pt N M := .inr (.inl a)
abbrev gad (m : Fin M) (k : Fin 5) : Pt N M := .inr (.inr (m, k))

/-- The fifth gadget point exists for multiplications only. -/
def Valid (S : Ops N M) : Pt N M → Prop
  | .inr (.inr (m, k)) => k = 4 → (S.op m).1 = false
  | _ => True

abbrev V (S : Ops N M) := {p : Pt N M // Valid S p}

def InPl (m : Fin M) : Pt N M → Prop
  | .inr (.inr (m', _)) => m' = m
  | _ => True

def pl (m0 : Fin M) : Pt N M → Fin M
  | .inr (.inr (m, _)) => m
  | _ => m0

/-- The coefficients of the gadget points `U, S, T, J, K`. -/
def gco {A : Type} [CommRing A] (add : Bool) (a b : A) : Fin 5 → Fin 3 → A :=
  if add then ![![0, 0, 1], ![0, 1, 1], ![a, 1, 1], ![-b, 0, 1], ![0, 0, 0]]
  else ![![0, 0, 1], ![0, 1, 1], ![0, 1, a], ![-1, 0, 1], ![-b, 0, 1]]

def co {A : Type} [CommRing A] (S : Ops N M) (w : Fin (N + 2) → A) : Pt N M → Fin 3 → A
  | .inl _ => ![1, 0, 0]
  | .inr (.inl a) => ![w a, 1, 0]
  | .inr (.inr (m, k)) => gco (S.op m).1 (w (S.op m).2.1) (w (S.op m).2.2.1) k

theorem map_co {A B : Type} [CommRing A] [CommRing B] (S : Ops N M) (w : Fin (N + 2) → A)
    (φ : A →+* B) (p : Pt N M) : φ ∘ co S w p = co S (φ ∘ w) p := by
  funext x
  rcases p with _ | a | ⟨m, k⟩
  · fin_cases x <;> simp [co]
  · fin_cases x <;> simp [co]
  · simp only [co, gco, Function.comp_apply]
    split <;> fin_cases k <;> fin_cases x <;> simp

/-- The equations of the scalar system, solved in `A`. -/
structure Scalar {A : Type} [CommRing A] (S : Ops N M) (w : Fin (N + 2) → A) : Prop where
  zero : w 0 = 0
  one : w 1 = 1
  add : ∀ m, (S.op m).1 = true → w (S.op m).2.1 + w (S.op m).2.2.1 = w (S.op m).2.2.2
  mul : ∀ m, (S.op m).1 = false → w (S.op m).2.1 * w (S.op m).2.2.1 = w (S.op m).2.2.2

theorem sol_iff {A : Type} [CommRing A] [Algebra ℚ A] (S : Ops N M) (w : Fin (N + 2) → A) :
    Sol (opEqs S) A w ↔ Scalar S w := by
  have ev : ∀ m, aeval w (opPoly (S.op m)) =
      (if (S.op m).1 then w (S.op m).2.1 + w (S.op m).2.2.1
        else w (S.op m).2.1 * w (S.op m).2.2.1) - w (S.op m).2.2.2 := by
    intro m
    unfold opPoly
    split <;> simp
  constructor
  · intro h
    refine ⟨?_, ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · simpa using h (X 0) (.inl (.inl rfl))
    · simpa [sub_eq_zero] using h (X 1 - 1) (.inl (.inr rfl))
    · simpa [ev, hm, sub_eq_zero] using h _ (.inr ⟨m, rfl⟩)
    · simpa [ev, hm, sub_eq_zero] using h _ (.inr ⟨m, rfl⟩)
  · rintro h f ((rfl | rfl) | ⟨m, rfl⟩)
    · simpa using h.zero
    · simpa [sub_eq_zero] using h.one
    · rw [ev]
      split
      · next hm => rw [h.add m hm, sub_self]
      · next hm => rw [h.mul m (Bool.eq_false_iff.mpr hm), sub_self]

/-! ### The key finite lemma -/

section Key
variable {A : Type} [CommRing A] {S : Ops N M} {v : Fin (N + 2) → ℚ}

theorem ne_zero_v (h : Separated S v) {a : Fin (N + 2)} (ha : a ≠ 0) : v a ≠ 0 :=
  fun k ↦ ha (h.inj (k.trans ((sol_iff S v).mp h.sol).zero.symm))

theorem operands (h : Separated S v) (m : Fin M) :
    v (S.op m).2.1 ≠ 0 ∧ v (S.op m).2.2.1 ≠ 0 ∧ ((S.op m).1 = false →
      v (S.op m).2.1 - 1 ≠ 0 ∧ v (S.op m).2.2.1 - 1 ≠ 0) := by
  have s := (sol_iff S v).mp h.sol
  have k : (S.op m).2.1 ≠ 0 ∧ (S.op m).2.2.1 ≠ 0 := by
    cases ho : (S.op m).1
    · exact ⟨(h.mul m ho).1, (h.mul m ho).2.1⟩
    · exact h.add m ho
  refine ⟨ne_zero_v h k.1, ne_zero_v h k.2, fun ho ↦ ⟨?_, ?_⟩⟩
  · exact fun e ↦ (h.mul m ho).2.2.1 (h.inj ((sub_eq_zero.mp e).trans s.one.symm))
  · exact fun e ↦ (h.mul m ho).2.2.2 (h.inj ((sub_eq_zero.mp e).trans s.one.symm))

theorem transfer_label (h : Separated S v) (w : Fin (N + 2) → A) {x y : Fin (N + 2)}
    (e : v x - v y = 0) : w x - w y = 0 := by
  rw [h.inj (sub_eq_zero.mp e), sub_self]

theorem gad3 (h : Separated S v) {w : Fin (N + 2) → A} (m : Fin M) (i j k : Fin 5) (ij : i < j)
    (jk : j < k) (hk : k = 4 → (S.op m).1 = false)
    (d : det3 (co S v (gad m i)) (co S v (gad m j)) (co S v (gad m k)) = 0) :
    det3 (co S w (gad m i)) (co S w (gad m j)) (co S w (gad m k)) = 0 := by
  obtain ⟨ha, hb, h1⟩ := operands h m
  simp only [co] at d ⊢
  cases ho : (S.op m).1
  · obtain ⟨ha1, hb1⟩ := h1 ho
    rw [ho] at d
    generalize v (S.op m).2.1 = a at *
    generalize v (S.op m).2.2.1 = b at *
    fin_cases i <;> fin_cases j <;> simp at ij <;> fin_cases k <;> simp at jk <;>
      simp [det3, gco] at d ⊢
    all_goals first
      | exact absurd d hb
      | exact absurd (by linear_combination -d) ha1
      | exact absurd (by linear_combination -d) hb1
      | exact absurd (show b * (a - 1) = 0 by linear_combination -d) (mul_ne_zero hb ha1)
  · rw [ho] at d
    have k4 : k ≠ 4 := fun e ↦ by simp [hk e] at ho
    generalize v (S.op m).2.1 = a at *
    generalize v (S.op m).2.2.1 = b at *
    fin_cases i <;> fin_cases j <;> simp at ij <;> fin_cases k <;> simp at jk k4 <;>
      simp [det3, gco] at d ⊢
    all_goals first
      | exact absurd d ha | exact absurd d hb

theorem gadH (m : Fin M) (i j : Fin 5) (ij : i < j) (hj : j = 4 → (S.op m).1 = false)
    (h : Separated S v) {w : Fin (N + 2) → A}
    (d : det3 (co S v (gad m i)) (co S v (gad m j)) (co S v hp) = 0) :
    det3 (co S w (gad m i)) (co S w (gad m j)) (co S w hp) = 0 := by
  obtain ⟨-, -, h1⟩ := operands h m
  simp only [co] at d ⊢
  cases ho : (S.op m).1
  · obtain ⟨ha1, -⟩ := h1 ho
    rw [ho] at d
    generalize v (S.op m).2.1 = a at *
    fin_cases i <;> fin_cases j <;> simp at ij <;> simp [det3, gco] at d ⊢
    exact absurd (by linear_combination d) ha1
  · rw [ho] at d
    have j4 : j ≠ 4 := fun e ↦ by simp [hj e] at ho
    fin_cases i <;> fin_cases j <;> simp at ij j4 <;> simp [det3, gco] at d ⊢

theorem gadL (m : Fin M) (i j : Fin 5) (ij : i < j) (hj : j = 4 → (S.op m).1 = false)
    (h : Separated S v) {w : Fin (N + 2) → A} (s : Scalar S w) (x : Fin (N + 2))
    (d : det3 (co S v (gad m i)) (co S v (gad m j)) (co S v (lab x)) = 0) :
    det3 (co S w (gad m i)) (co S w (gad m j)) (co S w (lab x)) = 0 := by
  obtain ⟨ha, hb, h1⟩ := operands h m
  have sv := (sol_iff S v).mp h.sol
  have tr : ∀ y, v x - v y = 0 → w x - w y = 0 := fun y ↦ transfer_label h w
  have t0 : v x = 0 → w x = 0 := fun e ↦ by
    simpa [s.zero] using tr 0 (by rw [sv.zero, e, sub_zero])
  have t1 : v x - 1 = 0 → w x - 1 = 0 := fun e ↦ by
    simpa [s.one] using tr 1 (by rw [sv.one, e])
  simp only [co] at d ⊢
  cases ho : (S.op m).1
  · obtain ⟨ha1, hb1⟩ := h1 ho
    have cv := sv.mul m ho
    have cw := s.mul m ho
    rw [ho] at d
    have ta := tr (S.op m).2.1
    have tb := tr (S.op m).2.2.1
    have tc := tr (S.op m).2.2.2
    rw [← cv, ← cw] at tc
    generalize v (S.op m).2.1 = a at *
    generalize v (S.op m).2.2.1 = b at *
    generalize w (S.op m).2.1 = a' at *
    generalize w (S.op m).2.2.1 = b' at *
    fin_cases i <;> fin_cases j <;> simp at ij <;> simp [det3, gco] at d ⊢
    all_goals first
      | exact absurd d hb
      | exact t0 d
      | exact absurd (by linear_combination -d) hb1
      | linear_combination t1 (by linear_combination d)
      | linear_combination tb (by linear_combination d)
      | linear_combination ta (by linear_combination d)
      | linear_combination tc (by linear_combination d)
      | have e := t0 ((mul_eq_zero.mp
          (show v x * (a - 1) = 0 by linear_combination d)).resolve_right ha1)
        rw [e]; ring
  · have cv := sv.add m ho
    have cw := s.add m ho
    rw [ho] at d
    have j4 : j ≠ 4 := fun e ↦ by simp [hj e] at ho
    have ta := tr (S.op m).2.1
    have tb := tr (S.op m).2.2.1
    have tc := tr (S.op m).2.2.2
    rw [← cv, ← cw] at tc
    generalize v (S.op m).2.1 = a at *
    generalize v (S.op m).2.2.1 = b at *
    generalize w (S.op m).2.1 = a' at *
    generalize w (S.op m).2.2.1 = b' at *
    fin_cases i <;> fin_cases j <;> simp at ij j4 <;> simp [det3, gco] at d ⊢
    all_goals first
      | exact absurd d hb
      | exact absurd d ha
      | exact t0 d
      | linear_combination -ta (by linear_combination -d)
      | linear_combination tb (by linear_combination d)
      | linear_combination tc (by linear_combination d)

def rank : Pt N M → ℕ
  | .inl _ => 5
  | .inr (.inl a) => 6 + a.val
  | .inr (.inr (_, k)) => k.val

theorem gco_two_ne (h : Separated S v) (m : Fin M) (k : Fin 5)
    (hk : k = 4 → (S.op m).1 = false) :
    gco (S.op m).1 (v (S.op m).2.1) (v (S.op m).2.2.1) k 2 ≠ 0 := by
  have ha := (operands h m).1
  cases ho : (S.op m).1
  · fin_cases k <;> simp [gco, ha]
  · have k4 : k ≠ 4 := fun e ↦ by simp [hk e] at ho
    fin_cases k <;> simp [gco] at k4 ⊢

theorem det3_scalar {x y z : Fin 3 → A} (hx : x 2 = 0) (hy : y 2 = 0) (hz : z 2 = 0) :
    det3 x y z = 0 := by simp [det3, hx, hy, hz]

theorem sym3 {α : Type} (r : α → ℕ) (Q : α → α → α → Prop) (s12 : ∀ a b c, Q a b c → Q b a c)
    (s23 : ∀ a b c, Q a b c → Q a c b) (h : ∀ a b c, r a ≤ r b → r b ≤ r c → Q a b c) (a b c) :
    Q a b c := by
  rcases le_total (r a) (r b) with x | x <;> rcases le_total (r b) (r c) with y | y <;>
    rcases le_total (r a) (r c) with z | z
  all_goals first
    | exact h a b c (by omega) (by omega)
    | exact s23 _ _ _ (h a c b (by omega) (by omega))
    | exact s12 _ _ _ (h b a c (by omega) (by omega))
    | exact s12 _ _ _ (s23 _ _ _ (h b c a (by omega) (by omega)))
    | exact s23 _ _ _ (s12 _ _ _ (h c a b (by omega) (by omega)))
    | exact s23 _ _ _ (s12 _ _ _ (s23 _ _ _ (h c b a (by omega) (by omega))))

/-- Points of one plane that are collinear at the mark are collinear for every solution. -/
theorem key (h : Separated S v) {w : Fin (N + 2) → A} (s : Scalar S w) (m : Fin M)
    (p q t : Pt N M) : Valid S p → Valid S q → Valid S t → InPl m p → InPl m q → InPl m t →
      p ≠ q → q ≠ t → p ≠ t → det3 (co S v p) (co S v q) (co S v t) = 0 →
      det3 (co S w p) (co S w q) (co S w t) = 0 := by
  refine sym3 rank (fun p q t ↦ Valid S p → Valid S q → Valid S t → InPl m p → InPl m q →
    InPl m t → p ≠ q → q ≠ t → p ≠ t → det3 (co S v p) (co S v q) (co S v t) = 0 →
    det3 (co S w p) (co S w q) (co S w t) = 0) ?_ ?_ ?_ p q t
  · intro a b c k vb va vc ib ia ic ne1 ne2 ne3 d
    have := k va vb vc ia ib ic ne1.symm ne3 ne2
      (by unfold det3 at d ⊢; linear_combination -d)
    unfold det3 at this ⊢; linear_combination -this
  · intro a b c k va vc vb ia ic ib ne1 ne2 ne3 d
    have := k va vb vc ia ib ic ne3 ne2.symm ne1
      (by unfold det3 at d ⊢; linear_combination -d)
    unfold det3 at this ⊢; linear_combination -this
  intro p q t pq qt vp vq vt ip iq it ne1 ne2 ne3 d
  rcases p with _ | x | ⟨m1, i⟩
  · rcases q with _ | y | ⟨m2, j⟩
    · exact absurd rfl ne1
    · rcases t with _ | z | ⟨m3, k⟩
      · exact det3_scalar rfl rfl rfl
      · exact det3_scalar rfl rfl rfl
      · simp only [rank] at qt; omega
    · simp only [rank] at pq; omega
  · rcases q with _ | y | ⟨m2, j⟩
    · simp only [rank] at pq; omega
    · rcases t with _ | z | ⟨m3, k⟩
      · exact det3_scalar rfl rfl rfl
      · exact det3_scalar rfl rfl rfl
      · simp only [rank] at qt; omega
    · simp only [rank] at pq; omega
  obtain rfl : m1 = m := ip
  have c := gco_two_ne h m1 i vp
  rcases q with _ | y | ⟨m2, j⟩
  · rcases t with _ | z | ⟨m3, k⟩
    · exact absurd rfl ne2
    · exact absurd (show gco (S.op m1).1 (v (S.op m1).2.1) (v (S.op m1).2.2.1) i 2 = 0 by
        simp [det3, co] at d; linear_combination d) c
    · simp only [rank] at qt; omega
  · rcases t with _ | z | ⟨m3, k⟩
    · simp only [rank] at qt; omega
    · have yz : v y - v z ≠ 0 := fun e ↦ ne2 (by rw [h.inj (sub_eq_zero.mp e)])
      simp [det3, co] at d
      exact (d.elim c yz).elim
    · simp only [rank] at qt; omega
  obtain rfl : m2 = m1 := iq
  have ij : i < j := lt_of_le_of_ne (show i.val ≤ j.val from pq) fun e ↦ ne1 (by rw [e])
  rcases t with _ | z | ⟨m3, k⟩
  · exact gadH m2 i j ij vq h d
  · exact gadL m2 i j ij vq h s z d
  obtain rfl : m3 = m2 := it
  exact gad3 h m3 i j k ij (lt_of_le_of_ne (show j.val ≤ k.val from qt) fun e ↦ ne2 (by rw [e]))
    vt d

theorem gad_pair (h : Separated S v) (m : Fin M) (i j : Fin 5) (ij : i < j)
    (hj : j = 4 → (S.op m).1 = false)
    (d : det3 (co S v (gad m i)) (co S v (gad m j)) ![1, 0, 0] = 0) :
    det3 (co S v (gad m i)) (co S v (gad m j)) ![0, 1, 0] ≠ 0 := by
  obtain ⟨-, hb, h1⟩ := operands h m
  have ha := (operands h m).1
  simp only [co] at d ⊢
  cases ho : (S.op m).1
  · obtain ⟨ha1, hb1⟩ := h1 ho
    rw [ho] at d
    generalize v (S.op m).2.1 = a at *
    generalize v (S.op m).2.2.1 = b at *
    fin_cases i <;> fin_cases j <;> simp at ij <;> simp [det3, gco] at d ⊢
    all_goals first
      | exact hb
      | exact ha1 (by linear_combination d)
      | exact fun e ↦ hb1 (by linear_combination -e)
  · rw [ho] at d
    have j4 : j ≠ 4 := fun e ↦ by simp [hj e] at ho
    fin_cases i <;> fin_cases j <;> simp at ij j4 <;> simp [det3, gco] at d ⊢
    all_goals first
      | exact hb
      | exact ha

theorem third (h : Separated S v) (m : Fin M) (p q : Pt N M) (vp : Valid S p) (vq : Valid S q)
    (ip : InPl m p) (iq : InPl m q) (ne : p ≠ q) :
    ∃ z, det3 (co S v p) (co S v q) z ≠ 0 := by
  suffices H : ∀ p q : Pt N M, rank p ≤ rank q → Valid S p → Valid S q → InPl m p → InPl m q →
      p ≠ q → ∃ z, det3 (co S v p) (co S v q) z ≠ 0 by
    rcases le_total (rank p) (rank q) with r | r
    · exact H p q r vp vq ip iq ne
    obtain ⟨z, hz⟩ := H q p r vq vp iq ip ne.symm
    refine ⟨z, fun e ↦ hz ?_⟩
    unfold det3 at e ⊢; linear_combination -e
  clear p q vp vq ip iq ne
  intro p q pq vp vq ip iq ne
  rcases p with _ | x | ⟨m1, i⟩
  · rcases q with _ | y | ⟨m2, j⟩
    · exact absurd rfl ne
    · exact ⟨![0, 0, 1], by simp [det3, co]⟩
    · simp only [rank] at pq; omega
  · rcases q with _ | y | ⟨m2, j⟩
    · simp only [rank] at pq; omega
    · have xy : v x - v y ≠ 0 := fun e ↦ ne (by rw [h.inj (sub_eq_zero.mp e)])
      exact ⟨![0, 0, 1], by simpa [det3, co] using xy⟩
    · simp only [rank] at pq; omega
  obtain rfl : m1 = m := ip
  have c := gco_two_ne h m1 i vp
  rcases q with _ | y | ⟨m2, j⟩
  · exact ⟨![0, 1, 0], by simpa [det3, co] using c⟩
  · exact ⟨![1, 0, 0], by simpa [det3, co] using c⟩
  obtain rfl : m2 = m1 := iq
  have ij : i < j := lt_of_le_of_ne (show i.val ≤ j.val from pq) fun e ↦ ne (by rw [e])
  by_cases d : det3 (co S v (gad m2 i)) (co S v (gad m2 j)) ![1, 0, 0] = 0
  · exact ⟨_, gad_pair h m2 i j ij vq d⟩
  · exact ⟨_, d⟩

end Key

/-! ### The marked vectors in `ℚ^(M+2)` -/

def frame {A ι : Type} (e f : ι → A) (g : Fin M → ι → A) (m : Fin M) : Fin 3 → ι → A :=
  ![e, f, g m]

theorem comb_pl {A ι : Type} [CommRing A] (e f : ι → A) (g : Fin M → ι → A) (S : Ops N M)
    (w : Fin (N + 2) → A) (m0 m : Fin M) (p : Pt N M) (ip : InPl m p) :
    comb (frame e f g (pl m0 p)) (co S w p) = comb (frame e f g m) (co S w p) := by
  rcases p with _ | x | ⟨m1, i⟩
  · simp [comb_eq, co, frame]
  · simp [comb_eq, co, frame]
  · obtain rfl : m1 = m := ip
    rfl

theorem map_comb {κ κ' : Type} (l : (κ → ℚ) →ₗ[ℚ] (κ' → ℚ)) (b : Fin 3 → κ → ℚ)
    (c : Fin 3 → ℚ) : l (comb b c) = comb (fun i ↦ l (b i)) c := by simp [comb]

section Marked
variable {S : Ops N M} {v : Fin (N + 2) → ℚ} (h : Separated S v) (m0 : Fin M)

abbrev E1 (M : ℕ) : Fin 2 ⊕ Fin M → ℚ := Pi.single (.inl 0) 1
abbrev E2 (M : ℕ) : Fin 2 ⊕ Fin M → ℚ := Pi.single (.inl 1) 1
abbrev Eg (m : Fin M) : Fin 2 ⊕ Fin M → ℚ := Pi.single (.inr m) 1

def uv (S : Ops N M) (v : Fin (N + 2) → ℚ) (m0 : Fin M) (p : Pt N M) : Fin 2 ⊕ Fin M → ℚ :=
  comb (frame (E1 M) (E2 M) Eg (pl m0 p)) (co S v p)

theorem li_E (m : Fin M) : LinearIndependent ℚ (frame (E1 M) (E2 M) Eg m) := by
  have inj : Function.Injective (![.inl 0, .inl 1, .inr m] : Fin 3 → Fin 2 ⊕ Fin M) := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp at e ⊢
  have := (Pi.linearIndependent_single_one (Fin 2 ⊕ Fin M) ℚ).comp _ inj
  have e : frame (E1 M) (E2 M) Eg m =
      (fun i ↦ Pi.single i (1 : ℚ)) ∘ ![.inl 0, .inl 1, .inr m] := by
    funext a; fin_cases a <;> rfl
  rw [e]; exact this

theorem uv_inr (p : Pt N M) (n : Fin M) : uv S v m0 p (.inr n) =
    if pl m0 p = n then co S v p 2 else 0 := by
  simp [uv, comb_eq, frame, Pi.single_apply, eq_comm]

include h in
theorem uv_gad (m : Fin M) (i : Fin 5) (vp : Valid S (gad m i)) :
    uv S v m0 (gad m i) (.inr m) ≠ 0 := by
  rw [uv_inr, ite_eq_left (by rfl)]
  exact gco_two_ne h m i vp

include h in
theorem uv_pair (p q : Pt N M) (vp : Valid S p) (vq : Valid S q) (ne : p ≠ q) :
    LinearIndependent ℚ ![uv S v m0 p, uv S v m0 q] := by
  by_cases c : ∃ m, InPl (N := N) m p ∧ InPl m q
  · obtain ⟨m, ip, iq⟩ := c
    obtain ⟨z, hz⟩ := third h m p q vp vq ip iq ne
    have l : LinearIndependent ℚ ![co S v p, co S v q] := by
      have := (li_of_det3 hz).comp Fin.castSucc (Fin.castSucc_injective _)
      have e : ![co S v p, co S v q, z] ∘ Fin.castSucc = ![co S v p, co S v q] := by
        funext a; fin_cases a <;> rfl
      rwa [e] at this
    have := li_comb (li_E m) l
    have e : (fun i ↦ comb (frame (E1 M) (E2 M) Eg m) (![co S v p, co S v q] i)) =
        ![uv S v m0 p, uv S v m0 q] := by
      unfold uv
      rw [comb_pl _ _ _ _ _ m0 m p ip, comb_pl _ _ _ _ _ m0 m q iq]
      funext a; fin_cases a <;> rfl
    rwa [e] at this
  · rcases p with _ | x | ⟨m, i⟩
    · rcases q with _ | y | ⟨m', j⟩
      · exact absurd ⟨m0, trivial, trivial⟩ c
      · exact absurd ⟨m0, trivial, trivial⟩ c
      · exact absurd ⟨m', trivial, rfl⟩ c
    · rcases q with _ | y | ⟨m', j⟩
      · exact absurd ⟨m0, trivial, trivial⟩ c
      · exact absurd ⟨m0, trivial, trivial⟩ c
      · exact absurd ⟨m', trivial, rfl⟩ c
    rcases q with _ | y | ⟨m', j⟩
    · exact absurd ⟨m, rfl, trivial⟩ c
    · exact absurd ⟨m, rfl, trivial⟩ c
    have mm : m ≠ m' := fun e ↦ c ⟨m, rfl, e.symm⟩
    rw [LinearIndependent.pair_iff]
    intro a b e
    have a0 := congrFun e (.inr m)
    have b0 := congrFun e (.inr m')
    have z1 : uv S v m0 (gad m i) (.inr m') = 0 := by rw [uv_inr]; exact ite_eq_right mm
    have z2 : uv S v m0 (gad m' j) (.inr m) = 0 := by rw [uv_inr]; exact ite_eq_right mm.symm
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, z1, z2, mul_zero,
      add_zero, zero_add] at a0 b0
    exact ⟨(mul_eq_zero.mp a0).resolve_right (uv_gad h m0 m i vp),
      (mul_eq_zero.mp b0).resolve_right (uv_gad h m0 m' j vq)⟩

include h in
/-- Dependent marked vectors lie in one plane, with vanishing determinant. -/
theorem uv_triple (p : Fin 3 → Pt N M) (vp : ∀ a, Valid S (p a)) (ne : Function.Injective p)
    (dep : ¬ LinearIndependent ℚ fun a ↦ uv S v m0 (p a)) :
    ∃ m, (∀ a, InPl m (p a)) ∧ det3 (co S v (p 0)) (co S v (p 1)) (co S v (p 2)) = 0 := by
  by_cases c : ∃ m, ∀ a, InPl (N := N) m (p a)
  · obtain ⟨m, c⟩ := c
    refine ⟨m, c, by_contra fun d ↦ dep ?_⟩
    have := li_comb (li_E m) (li_of_det3 d)
    have e : (fun i ↦ comb (frame (E1 M) (E2 M) Eg m)
        (![co S v (p 0), co S v (p 1), co S v (p 2)] i)) = fun a ↦ uv S v m0 (p a) := by
      funext a
      unfold uv
      rw [comb_pl _ _ _ _ _ m0 m (p a) (c a)]
      fin_cases a <;> rfl
    rwa [e] at this
  refine absurd ?_ dep
  have out : ∀ m, ∃ a n, ∃ i, p a = gad n i ∧ n ≠ m := by
    intro m
    obtain ⟨a, ha⟩ := not_forall.mp fun k ↦ c ⟨m, k⟩
    rcases e : p a with _ | x | ⟨n, i⟩ <;> rw [e] at ha
    · exact absurd trivial ha
    · exact absurd trivial ha
    · exact ⟨a, n, i, e, ha⟩
  obtain ⟨a, m1, i, ea, -⟩ := out m0
  obtain ⟨b, m2, j, eb, mm⟩ := out m1
  have ab : a ≠ b := fun e ↦ by
    rw [e, eb] at ea
    simp only [Sum.inr.injEq, Prod.mk.injEq] at ea
    exact mm ea.1
  obtain ⟨k, ka, kb⟩ : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
    have : ∀ a b : Fin 3, ∃ k, k ≠ a ∧ k ≠ b := by decide
    exact this a b
  have go : ∀ (a b : Fin 3) (m1 m2 : Fin M) (i j : Fin 5), p a = gad m1 i → p b = gad m2 j →
      m2 ≠ m1 → a ≠ b → k ≠ a → k ≠ b → uv S v m0 (p k) (.inr m1) = 0 →
      LinearIndependent ℚ fun a ↦ uv S v m0 (p a) := by
    intro a b m1 m2 i j ea eb mm ab ka kb z
    refine li_three _ ab kb.symm ka.symm (.inr m1) ?_ ?_ z
      (uv_pair h m0 _ _ (vp b) (vp k) (ne.ne kb.symm))
    · rw [ea]; exact uv_gad h m0 m1 i (ea ▸ vp a)
    · rw [eb, uv_inr]; exact ite_eq_right mm
  by_cases z : uv S v m0 (p k) (.inr m1) = 0
  · exact go a b m1 m2 i j ea eb mm ab ka kb z
  refine go b a m2 m1 j i eb ea mm.symm ab.symm kb ka ?_
  rw [uv_inr] at z ⊢
  split at z
  · next e => exact ite_eq_right (e ▸ mm.symm)
  · exact absurd rfl z
end Marked

/-! ### The marked configuration -/

abbrev vlab (S : Ops N M) (a : Fin (N + 2)) : V S := ⟨lab a, trivial⟩
abbrev vhp (S : Ops N M) : V S := ⟨hp, trivial⟩
abbrev vgad (S : Ops N M) (m : Fin M) (k : Fin 5) (hk : k = 4 → (S.op m).1 = false) : V S :=
  ⟨gad m k, hk⟩
abbrev vU (S : Ops N M) (m : Fin M) : V S := vgad S m 0 fun e ↦ absurd e (by decide)
abbrev vS (S : Ops N M) (m : Fin M) : V S := vgad S m 1 fun e ↦ absurd e (by decide)

/-- The marked vector of a point. -/
def mv (S : Ops N M) (v : Fin (N + 2) → ℚ) (m0 : Fin M) {r : ℕ} (e f : Fin r → ℚ)
    (g : Fin M → Fin r → ℚ) (p : Pt N M) : Fin r → ℚ :=
  comb (frame e f g (pl m0 p)) (co S v p)

structure Data (S : Ops N M) (v : Fin (N + 2) → ℚ) (m0 : Fin M) (r : ℕ) where
  e : Fin r → ℚ
  f : Fin r → ℚ
  g : Fin M → Fin r → ℚ
  t0 : Fin r
  n : ℕ
  pt : Fin n ≃ V S
  t : Fin n → Fin r
  hf : f t0 = 1
  ht0 : t (pt.symm (vlab S 0)) = t0
  hmv : ∀ i, mv S v m0 e f g (pt i).1 (t i) ≠ 0
  cfg : IsConfig (fun i ↦ (mv S v m0 e f g (pt i).1 (t i))⁻¹ • mv S v m0 e f g (pt i).1) t
  li : ∀ m, LinearIndependent ℚ (frame e f g m)
  dep : ∀ q : Fin 3 → Fin n, Function.Injective q →
    ¬ LinearIndependent ℚ (fun a ↦ (mv S v m0 e f g (pt (q a)).1 (t (q a)))⁻¹ •
      mv S v m0 e f g (pt (q a)).1) →
    ∃ m, (∀ a, InPl m (pt (q a)).1) ∧ det3 (co S v (pt (q 0)).1) (co S v (pt (q 1)).1)
      (co S v (pt (q 2)).1) = 0

theorem li_scale {r : ℕ} {ι : Type} {w : ι → Fin r → ℚ} (c : ι → ℚ) (hc : ∀ i, c i ≠ 0)
    (h : LinearIndependent ℚ w) : LinearIndependent ℚ fun i ↦ c i • w i :=
  h.units_smul fun i ↦ Units.mk0 (c i) (hc i)

theorem exists_data {S : Ops N M} {v : Fin (N + 2) → ℚ} (h : Separated S v) (m0 : Fin M)
    {r : ℕ} (hr : 3 ≤ r) (hrM : r ≤ M + 2) : Nonempty (Data S v m0 r) := by
  classical
  have v0 : v 0 = 0 := ((sol_iff S v).mp h.sol).zero
  obtain ⟨j⟩ : Nonempty (Fin r ↪ Fin 2 ⊕ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let I := {x : Fin 2 → Pt N M // LinearIndependent ℚ fun a ↦ uv S v m0 (x a)} ⊕
    {x : Fin 3 → Pt N M // LinearIndependent ℚ fun a ↦ uv S v m0 (x a)} ⊕ Unit
  let c : I → ℕ := Sum.elim (fun _ ↦ 2) (Sum.elim (fun _ ↦ 3) fun _ ↦ r)
  let u : ∀ i : I, Fin (c i) → Fin 2 ⊕ Fin M → ℚ := fun i ↦ match i with
    | .inl x => fun a ↦ uv S v m0 (x.1 a)
    | .inr (.inl x) => fun a ↦ uv S v m0 (x.1 a)
    | .inr (.inr _) => fun a ↦ Pi.single (j a) 1
  obtain ⟨l0, hl0⟩ := general_position (r := r) c
    (fun i ↦ by rcases i with _ | _ | _ <;> simp [c] <;> omega) u (fun i ↦ by
      rcases i with x | x | x
      · exact x.2
      · exact x.2
      · exact (Pi.linearIndependent_single_one (Fin 2 ⊕ Fin M) ℚ).comp _ j.injective)
  have two : ∀ p q : V S, p ≠ q →
      LinearIndependent ℚ ![l0 (uv S v m0 p.1), l0 (uv S v m0 q.1)] := by
    intro p q ne
    have k : LinearIndependent ℚ fun a ↦ uv S v m0 (![p.1, q.1] a) := by
      have := uv_pair h m0 p.1 q.1 p.2 q.2 (fun e ↦ ne (Subtype.ext e))
      convert this using 1
      funext a; fin_cases a <;> rfl
    have k' : LinearIndependent ℚ fun a : Fin 2 ↦ l0 (uv S v m0 (![p.1, q.1] a)) :=
      hl0 (.inl ⟨_, k⟩)
    convert k' using 1
    funext a; fin_cases a <;> rfl
  have u0 : uv S v m0 (lab 0) = E2 M := by simp [uv, comb_eq, co, frame, v0]
  have n0 : l0 (E2 M) ≠ 0 := by
    rw [← u0]
    exact (two (vlab S 0) (vhp S) (by simp [Subtype.ext_iff])).ne_zero 0
  obtain ⟨t0, ht0⟩ := Function.ne_iff.mp n0
  let l := (l0 (E2 M) t0)⁻¹ • l0
  have scale : ∀ {ι : Type} (w : ι → Fin 2 ⊕ Fin M → ℚ), LinearIndependent ℚ (fun a ↦ l0 (w a)) →
      LinearIndependent ℚ fun a ↦ l (w a) := fun w k ↦
    li_scale _ (fun _ ↦ inv_ne_zero ht0) k
  let e := l (E1 M)
  let f := l (E2 M)
  let g := fun m ↦ l (Eg m)
  have lmv : ∀ p, l (uv S v m0 p) = mv S v m0 e f g p := by
    intro p
    rw [uv, map_comb]
    unfold mv
    congr 1
    funext a; fin_cases a <;> rfl
  have lfr : ∀ m, (fun a ↦ l (frame (E1 M) (E2 M) Eg m a)) = frame e f g m := by
    intro m; funext a; fin_cases a <;> rfl
  have two' : ∀ p q : V S, p ≠ q →
      LinearIndependent ℚ ![mv S v m0 e f g p.1, mv S v m0 e f g q.1] := by
    intro p q ne
    have := scale ![uv S v m0 p.1, uv S v m0 q.1] (by
      convert two p q ne using 1
      funext a; fin_cases a <;> rfl)
    convert this using 1
    funext a; fin_cases a <;> simp [lmv]
  have nz : ∀ p : V S, mv S v m0 e f g p.1 ≠ 0 := by
    intro p
    by_cases k : p = vhp S
    · exact (two' p (vlab S 0) (by rw [k]; simp [Subtype.ext_iff])).ne_zero 0
    · exact (two' p (vhp S) k).ne_zero 0
  let n := Fintype.card (V S)
  let pt : Fin n ≃ V S := (Fintype.equivFin (V S)).symm
  have hf : f t0 = 1 := by
    change ((l0 (E2 M) t0)⁻¹ • l0 (E2 M)) t0 = 1
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ht0]
  have mlab : mv S v m0 e f g (lab 0) = f := by
    rw [← lmv, u0]
  choose t1 ht1 using fun p : V S ↦ Function.ne_iff.mp (nz p)
  let t : Fin n → Fin r := fun i ↦ if pt i = vlab S 0 then t0 else t1 (pt i)
  have hmv : ∀ i, mv S v m0 e f g (pt i).1 (t i) ≠ 0 := by
    intro i
    simp only [t]
    split
    · next k => rw [k, mlab, hf]; exact one_ne_zero
    · exact ht1 _
  let P := fun i ↦ (mv S v m0 e f g (pt i).1 (t i))⁻¹ • mv S v m0 e f g (pt i).1
  have back : ∀ p : V S, mv S v m0 e f g p.1 ∈ Submodule.span ℚ (Set.range P) := by
    intro p
    have k : mv S v m0 e f g p.1 =
        mv S v m0 e f g p.1 (t (pt.symm p)) • P (pt.symm p) := by
      have := hmv (pt.symm p)
      simp only [P, pt.apply_symm_apply] at this ⊢
      rw [smul_inv_smul₀ this]
    rw [k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine ⟨⟨e, f, g, t0, n, pt, t, hf, by simp [t], hmv, ⟨fun i ↦ ?_, fun i k ik ↦ ?_, ?_⟩,
    fun m ↦ ?_, fun q inj dep ↦ ?_⟩⟩
  · simp [hmv i]
  · have := li_scale ![(mv S v m0 e f g (pt i).1 (t i))⁻¹, (mv S v m0 e f g (pt k).1 (t k))⁻¹]
      (fun a ↦ by fin_cases a <;> simp [hmv]) (two' (pt i) (pt k) (pt.injective.ne ik))
    convert this using 1
    funext a; fin_cases a <;> rfl
  · have basis := scale (fun a ↦ Pi.single (j a) 1) (hl0 (.inr (.inr ())))
    have : Nonempty (Fin r) := ⟨t0⟩
    refine top_unique ((basis.span_eq_top_of_card_eq_finrank (by simp)).ge.trans ?_)
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p : V S, uv S v m0 p.1 = Pi.single (j a) 1 := by
      rcases j a with k | m
      · fin_cases k
        · exact ⟨vhp S, by simp [uv, comb_eq, co, frame]⟩
        · exact ⟨vlab S 0, u0⟩
      · refine ⟨vU S m, ?_⟩
        cases ho : (S.op m).1 <;> simp [uv, comb_eq, co, gco, frame, pl, ho]
    change l (Pi.single (j a) 1) ∈ _
    rw [← hp, lmv]
    exact back p
  · have := scale (frame (E1 M) (E2 M) Eg m) (by
      have k : LinearIndependent ℚ fun a ↦
          uv S v m0 (![hp, lab 0, gad m 0] a) := by
        have e' : (fun a ↦ uv S v m0 (![hp, lab 0, gad m 0] a)) = frame (E1 M) (E2 M) Eg m := by
          funext a
          fin_cases a
          · simp [uv, comb_eq, co, frame]
          · exact u0
          · cases ho : (S.op m).1 <;> simp [uv, comb_eq, co, gco, frame, pl, ho]
        rw [e']; exact li_E m
      have k' : LinearIndependent ℚ fun a : Fin 3 ↦
          l0 (uv S v m0 (![hp, lab 0, gad m 0] a)) := hl0 (.inr (.inl ⟨_, k⟩))
      convert k' using 1
      funext a
      fin_cases a
      · simp [uv, comb_eq, co, frame]
      · exact congrArg l0 u0.symm
      · cases ho : (S.op m).1 <;> simp [uv, comb_eq, co, gco, frame, pl, ho])
    rwa [lfr] at this
  · refine uv_triple h m0 (fun a ↦ (pt (q a)).1) (fun a ↦ (pt (q a)).2)
      (fun a b k ↦ inj (pt.injective (Subtype.ext k))) fun k ↦ dep ?_
    have := scale (fun a ↦ uv S v m0 (pt (q a)).1) (hl0 (.inr (.inl ⟨fun a ↦ (pt (q a)).1, k⟩)))
    simp only [lmv] at this
    exact li_scale _ (fun a ↦ inv_ne_zero (hmv (q a))) this

/-! ### Gadgets -/

section Gadget
variable {A : Type} [CommRing A] {r : ℕ}

theorem inverse_eq_of_mul {a n : A} (u : IsUnit a) (h : n * a = 1) :
    Ring.inverse a = n := by
  calc Ring.inverse a = n * a * Ring.inverse a := by rw [h, one_mul]
    _ = n := Ring.mul_inverse_cancel_right _ _ u

theorem span_br {x y z : Fin r → A} (h : Col x y z) (s : Fin r × Fin r) (u : IsUnit (br x y s)) :
    z = (Ring.inverse (br x y s) * br z y s) • x + (Ring.inverse (br x y s) * br x z s) • y :=
  span2 h (LinearMap.proj s.1) (LinearMap.proj s.2) rfl u

theorem exists_dual {b : Fin 3 → Fin r → A} {ν : Fin 3 → Fin r}
    (u : IsUnit (Matrix.of fun i j ↦ b i (ν j)).det) :
    ∃ φ : Fin 3 → (Fin r → A) →ₗ[A] A, ∀ c k, φ k (comb b c) = c k := by
  let B : Matrix (Fin 3) (Fin 3) A := Matrix.of fun i x ↦ b x (ν i)
  have uB : IsUnit B.det := by rw [← Matrix.det_transpose]; exact u
  let φ : Fin 3 → (Fin r → A) →ₗ[A] A := fun k ↦
    (LinearMap.proj k).comp ((B⁻¹.mulVecLin).comp (LinearMap.funLeft A A ν))
  have d : ∀ k x, φ k (b x) = (1 : Matrix (Fin 3) (Fin 3) A) k x := fun k x ↦ by
    rw [← Matrix.nonsing_inv_mul B uB]; rfl
  refine ⟨φ, fun c k ↦ ?_⟩
  simp only [comb, map_sum, map_smul, d, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable {b : Fin 3 → Fin r → A} {φ : Fin 3 → (Fin r → A) →ₗ[A] A}
  (dual : ∀ c k, φ k (comb b c) = c k)

theorem unit_of_norm {y z : Fin r → A} {μ : A} (e : y = μ • z) (n : ∃ ρ, y ρ = 1) : IsUnit μ := by
  obtain ⟨ρ, n⟩ := n
  rw [e] at n
  exact .of_mul_eq_one (z ρ) n

include dual in
theorem det_of_col {x y z : Fin r → A} {c1 c2 c3 : Fin 3 → A} {m1 m2 m3 : A} (h : Col x y z)
    (e1 : x = m1 • comb b c1) (e2 : y = m2 • comb b c2) (e3 : z = m3 • comb b c3)
    (u1 : IsUnit m1) (u2 : IsUnit m2) (u3 : IsUnit m3) : det3 c1 c2 c3 = 0 := by
  have k := det_fun_eq_zero h φ
  rw [Matrix.det_fin_three] at k
  simp [e1, e2, e3, dual] at k
  refine ((u1.mul u2).mul u3).mul_right_eq_zero.mp ?_
  unfold det3
  linear_combination k

include dual in
/-- A point on the line through two of the basic points. -/
theorem on_line {x y z : Fin r → A} {c1 c2 : Fin 3 → A} {m1 m2 : A} (h : Col x y z)
    (e1 : x = m1 • comb b c1) (e2 : y = m2 • comb b c2) (u1 : IsUnit m1) (u2 : IsUnit m2)
    (i j : Fin 3) (d : c1 i * c2 j - c2 i * c1 j = 1 ∨ c1 i * c2 j - c2 i * c1 j = -1) :
    ∃ α β : A, z = comb b (α • c1 + β • c2) := by
  have hD : φ i x * φ j y - φ i y * φ j x = m1 * m2 * (c1 i * c2 j - c2 i * c1 j) := by
    simp [e1, e2, dual]; ring
  have u : IsUnit (m1 * m2 * (c1 i * c2 j - c2 i * c1 j)) := by
    refine (u1.mul u2).mul ?_
    rcases d with d | d <;> rw [d]
    · exact isUnit_one
    · exact isUnit_one.neg
  have k := span2 h (φ i) (φ j) hD u
  generalize Ring.inverse (m1 * m2 * (c1 i * c2 j - c2 i * c1 j)) *
    (φ i z * φ j y - φ i y * φ j z) = α at k
  generalize Ring.inverse (m1 * m2 * (c1 i * c2 j - c2 i * c1 j)) *
    (φ i x * φ j z - φ i z * φ j x) = β at k
  refine ⟨α * m1, β * m2, ?_⟩
  rw [k, e1, e2]
  simp only [comb_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  module

variable {H U S' T J La Lb Lc : Fin r → A} {mh mu ms ma mb mc wa wb wc : A}
  (eH : H = mh • comb b ![1, 0, 0]) (uh : IsUnit mh)
  (eU : U = mu • comb b ![0, 0, 1]) (uu : IsUnit mu)
  (eS : S' = ms • comb b ![0, 1, 1]) (us : IsUnit ms)
  (ea : La = ma • comb b ![wa, 1, 0]) (ua : IsUnit ma)
  (eb : Lb = mb • comb b ![wb, 1, 0]) (ub : IsUnit mb)
  (ec : Lc = mc • comb b ![wc, 1, 0]) (uc : IsUnit mc)

include dual eH uh eU uu in
theorem on_UH (h : Col U J H) : ∃ q c : A, J = comb b ![q, 0, c] := by
  obtain ⟨α, β, k⟩ := on_line dual (z := J) (x := U) (y := H)
    (fun ν ↦ by
      have := h ν
      rw [Matrix.det_fin_three] at this ⊢
      simp at this ⊢
      linear_combination -this) eU eH uu uh 2 0 (by simp)
  exact ⟨β, α, by rw [k]; congr 1; ext i; fin_cases i <;> simp⟩

include dual eH uh eU uu eS us eb ub in
theorem on_J (hUJH : Col U J H) (hSJ : Col S' J Lb) (nJ : ∃ ρ, J ρ = 1) :
    ∃ c : A, IsUnit c ∧ J = c • comb b ![-wb, 0, 1] := by
  obtain ⟨q, c, k⟩ := on_UH dual eH uh eU uu hUJH
  have d := det_of_col dual (m2 := 1) (c2 := ![q, 0, c]) hSJ eS (by rw [one_smul, k]) eb us
    isUnit_one ub
  simp [det3] at d
  have e : J = c • comb b ![-wb, 0, 1] := by
    have : q = -(c * wb) := by linear_combination d
    rw [k, this]
    simp only [comb_eq, Matrix.cons_val]
    module
  exact ⟨c, unit_of_norm e nJ, e⟩

include dual eH uh eU uu eS us ea ua eb ub ec uc in
theorem add_gadget (l1 : Col S' H T) (l2 : Col U T La) (l3 : Col U J H) (l4 : Col S' J Lb)
    (l5 : Col T J Lc) (nT : ∃ ρ, T ρ = 1) (nJ : ∃ ρ, J ρ = 1) :
    (∃ s : A, T = s • comb b ![wa, 1, 1]) ∧ (∃ c : A, J = c • comb b ![-wb, 0, 1]) ∧
      wa + wb = wc := by
  obtain ⟨α, β, k⟩ := on_line dual l1 eS eH us uh 1 0 (by simp)
  have k' : T = comb b ![β, α, α] := by
    rw [k]; congr 1; ext i; fin_cases i <;> simp
  have d := det_of_col dual (m2 := 1) (c2 := ![β, α, α]) l2 eU (by rw [one_smul, k']) ea uu
    isUnit_one ua
  simp [det3] at d
  have eT : T = α • comb b ![wa, 1, 1] := by
    have : β = α * wa := by linear_combination d
    rw [k', this]
    simp only [comb_eq, Matrix.cons_val]
    module
  obtain ⟨c, u, eJ⟩ := on_J dual eH uh eU uu eS us eb ub l3 l4 nJ
  have d' := det_of_col dual l5 eT eJ ec (unit_of_norm eT nT) u uc
  simp [det3] at d'
  exact ⟨⟨α, eT⟩, ⟨c, eJ⟩, by linear_combination -d'⟩

include dual eH uh eU uu eS us ea ua eb ub ec uc in
theorem mul_gadget {K L1 : Fin r → A} {m1 : A} (e1 : L1 = m1 • comb b ![1, 1, 0])
    (u1 : IsUnit m1) (l1 : Col U J H) (l2 : Col S' J L1) (l3 : Col U K H) (l4 : Col S' K Lb)
    (l5 : Col U S' T) (l6 : Col T J La) (l7 : Col T K Lc) (nT : ∃ ρ, T ρ = 1)
    (nJ : ∃ ρ, J ρ = 1) (nK : ∃ ρ, K ρ = 1) :
    (∃ s : A, T = s • comb b ![0, 1, wa]) ∧ (∃ c : A, J = c • comb b ![-1, 0, 1]) ∧
      (∃ c : A, K = c • comb b ![-wb, 0, 1]) ∧ wa * wb = wc := by
  obtain ⟨c, u, eJ⟩ := on_J dual eH uh eU uu eS us e1 u1 l1 l2 nJ
  obtain ⟨c', u', eK⟩ := on_J dual eH uh eU uu eS us eb ub l3 l4 nK
  obtain ⟨α, β, k⟩ := on_line dual l5 eU eS uu us 1 2 (by simp)
  have k' : T = comb b ![0, β, α + β] := by
    rw [k]; congr 1; ext i; fin_cases i <;> simp
  have d := det_of_col dual (m1 := 1) (c1 := ![0, β, α + β]) l6 (by rw [one_smul, k']) eJ ea
    isUnit_one u ua
  simp [det3] at d
  have eT : T = β • comb b ![0, 1, wa] := by
    have : α + β = β * wa := by linear_combination -d
    rw [k', this]
    simp only [comb_eq, Matrix.cons_val]
    module
  have d' := det_of_col dual l7 eT eK ec (unit_of_norm eT nT) u' uc
  simp [det3] at d'
  exact ⟨⟨β, eT⟩, ⟨c, eJ⟩, ⟨c', eK⟩, by linear_combination -d'⟩

end Gadget

/-! ### The two maps -/

section Maps
variable {S : Ops N M} {v : Fin (N + 2) → ℚ} {m0 : Fin M} {r : ℕ} (D : Data S v m0 r)

abbrev Free := Fin r ⊕ (Fin M × Fin r) ⊕ {ν : Fin r // ν ≠ D.t0}

variable {A B : Type} [CommRing A] [CommRing B]

def xe (x : Fin (N + 2) ⊕ Free D → A) : Fin r → A := fun ν ↦ x (.inr (.inl ν))
def xg (x : Fin (N + 2) ⊕ Free D → A) : Fin M → Fin r → A :=
  fun m ν ↦ x (.inr (.inr (.inl (m, ν))))
def xf (x : Fin (N + 2) ⊕ Free D → A) : Fin r → A :=
  fun ν ↦ if h : ν = D.t0 then 1 else x (.inr (.inr (.inr ⟨ν, h⟩)))

def Fv (x : Fin (N + 2) ⊕ Free D → A) (i : Fin D.n) : Fin r → A :=
  comb (frame (xe D x) (xf D x) (xg D x) (pl m0 (D.pt i).1)) (co S (x ∘ .inl) (D.pt i).1)

noncomputable def Fm (x : Fin (N + 2) ⊕ Free D → A) (q : Fin D.n × Fin r) : A :=
  Ring.inverse (Fv D x q.1 (D.t q.1)) * Fv D x q.1 q.2

noncomputable def py (y : Fin D.n × Fin r → A) (p : V S) : Fin r → A :=
  fun ν ↦ y (D.pt.symm p, ν)

variable (σ : Fin r × Fin r) (τ : Fin M → Fin r × Fin r) (ν : Fin M → Fin 3 → Fin r)

noncomputable def gw' (y : Fin D.n × Fin r → A) (a : Fin (N + 2)) : A :=
  br (py D y (vlab S 0)) (py D y (vlab S a)) σ *
    Ring.inverse (br (py D y (vlab S a)) (py D y (vhp S)) σ)

noncomputable def gk (y : Fin D.n × Fin r → A) (m : Fin M) : A :=
  br (py D y (vS S m)) (py D y (vlab S 0)) (τ m) *
    Ring.inverse (br (py D y (vU S m)) (py D y (vS S m)) (τ m))

noncomputable def gw (y : Fin D.n × Fin r → A) (a : Fin (N + 2)) : A :=
  gw' D σ y a * Ring.inverse (gw' D σ y 1)

noncomputable def ge (y : Fin D.n × Fin r → A) : Fin r → A := gw' D σ y 1 • py D y (vhp S)

noncomputable def gg (y : Fin D.n × Fin r → A) (m : Fin M) : Fin r → A :=
  gk D τ y m • py D y (vU S m)

noncomputable def Gm (y : Fin D.n × Fin r → A) : Fin (N + 2) ⊕ Free D → A :=
  Sum.elim (gw D σ y) (Sum.elim (ge D σ y)
    (Sum.elim (fun q ↦ gg D τ y q.1 q.2) fun μ ↦ py D y (vlab S 0) μ.1))

abbrev Minor (N M : ℕ) := Fin (N + 2) ⊕ Fin 2 ⊕ (Fin M × Fin 4)

/-- The minors which `G` needs to be units. -/
noncomputable def mn (y : Fin D.n × Fin r → A) : Minor N M → A
  | .inl a => br (py D y (vlab S a)) (py D y (vhp S)) σ
  | .inr (.inl k) => ![br (py D y (vlab S 0)) (py D y (vlab S 1)) σ,
      br (py D y (vlab S 0)) (py D y (vhp S)) σ] k
  | .inr (.inr (m, k)) => ![br (py D y (vU S m)) (py D y (vlab S 0)) (τ m),
      br (py D y (vU S m)) (py D y (vS S m)) (τ m),
      br (py D y (vS S m)) (py D y (vlab S 0)) (τ m),
      (Matrix.of fun i j ↦
        ![py D y (vhp S), py D y (vlab S 0), py D y (vU S m)] i (ν m j)).det] k

theorem map_br (φ : A →+* B) (x y : Fin r → A) (s : Fin r × Fin r) :
    φ (br x y s) = br (φ ∘ x) (φ ∘ y) s := by simp [br]

theorem map_mn (φ : A →+* B) (y : Fin D.n × Fin r → A) (j : Minor N M) :
    φ (mn D σ τ ν y j) = mn D σ τ ν (φ ∘ y) j := by
  rcases j with a | k | ⟨m, k⟩
  · exact map_br φ _ _ _
  · fin_cases k <;> exact map_br φ _ _ _
  · fin_cases k
    · exact map_br φ _ _ _
    · exact map_br φ _ _ _
    · exact map_br φ _ _ _
    · change φ (Matrix.det _) = Matrix.det _
      rw [RingHom.map_det]
      congr 1
      ext i j
      fin_cases i <;> rfl

theorem map_xf (φ : A →+* B) (x : Fin (N + 2) ⊕ Free D → A) : φ ∘ xf D x = xf D (φ ∘ x) := by
  funext μ
  simp only [xf, Function.comp_apply]
  split
  · exact map_one φ
  · rfl

theorem map_Fv (φ : A →+* B) (x : Fin (N + 2) ⊕ Free D → A) (i : Fin D.n) :
    φ ∘ Fv D x i = Fv D (φ ∘ x) i := by
  have e : (fun k ↦ φ ∘ frame (xe D x) (xf D x) (xg D x) (pl m0 (D.pt i).1) k) =
      frame (xe D (φ ∘ x)) (xf D (φ ∘ x)) (xg D (φ ∘ x)) (pl m0 (D.pt i).1) := by
    funext k
    fin_cases k
    · rfl
    · exact map_xf D φ x
    · rfl
  have c : co S ((φ ∘ x) ∘ .inl) (D.pt i).1 = φ ∘ co S (x ∘ .inl) (D.pt i).1 :=
    (map_co S _ φ _).symm
  unfold Fv
  rw [← e, c]
  funext μ
  simp [comb_eq]

theorem map_inverse (φ : A →+* B) {a : A} (u : IsUnit a) :
    φ (Ring.inverse a) = Ring.inverse (φ a) := by
  obtain ⟨a, rfl⟩ := u
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map (φ : A →* B) a)).symm

theorem map_Fm (φ : A →+* B) (x : Fin (N + 2) ⊕ Free D → A)
    (u : ∀ i, IsUnit (Fv D x i (D.t i))) : Fm D (φ ∘ x) = φ ∘ Fm D x := by
  funext q
  have e : ∀ μ, Fv D (φ ∘ x) q.1 μ = φ (Fv D x q.1 μ) := fun μ ↦
    (congrFun (map_Fv D φ x q.1) μ).symm
  simp only [Fm, Function.comp_apply, e, map_mul, map_inverse φ (u q.1)]

theorem map_Gm (φ : A →+* B) (y : Fin D.n × Fin r → A) (u : ∀ j, IsUnit (mn D σ τ ν y j)) :
    Gm D σ τ (φ ∘ y) = φ ∘ Gm D σ τ y := by
  have hpy : ∀ p, py D (φ ∘ y) p = φ ∘ py D y p := fun _ ↦ rfl
  have h1 : ∀ a, gw' D σ (φ ∘ y) a = φ (gw' D σ y a) := by
    intro a
    have k : IsUnit (br (py D y (vlab S a)) (py D y (vhp S)) σ) := u (.inl a)
    unfold gw'
    rw [map_mul, map_inverse φ k, map_br, map_br]
    rfl
  have h2 : ∀ m, gk D τ (φ ∘ y) m = φ (gk D τ y m) := by
    intro m
    have k : IsUnit (br (py D y (vU S m)) (py D y (vS S m)) (τ m)) := u (.inr (.inr (m, 1)))
    unfold gk
    rw [map_mul, map_inverse φ k, map_br, map_br]
    rfl
  have u1 : IsUnit (gw' D σ y 1) := by
    have a : IsUnit (br (py D y (vlab S 0)) (py D y (vlab S 1)) σ) := u (.inr (.inl 0))
    exact a.mul (u (.inl 1)).ringInverse
  funext q
  rcases q with a | μ | ⟨m, μ⟩ | μ
  · change gw' D σ (φ ∘ y) a * Ring.inverse (gw' D σ (φ ∘ y) 1) =
      φ (gw' D σ y a * Ring.inverse (gw' D σ y 1))
    rw [h1, h1, map_mul, map_inverse φ u1]
  · change gw' D σ (φ ∘ y) 1 * φ (py D y (vhp S) μ) = φ (gw' D σ y 1 * py D y (vhp S) μ)
    rw [h1, map_mul]
  · change gk D τ (φ ∘ y) m * φ (py D y (vU S m) μ) = φ (gk D τ y m * py D y (vU S m) μ)
    rw [h2, map_mul]
  · rfl

/-! ### Shapes of the points -/

/-- The points `H`, `lab a`, `U`, `S` as multiples of the basic vectors. -/
structure Shape (y : Fin D.n × Fin r → A) (w : Fin (N + 2) → A) (e : Fin r → A)
    (g : Fin M → Fin r → A) where
  mh : A
  ml : Fin (N + 2) → A
  mu : Fin M → A
  ms : Fin M → A
  uh : IsUnit mh
  ul : ∀ a, IsUnit (ml a)
  uu : ∀ m, IsUnit (mu m)
  us : ∀ m, IsUnit (ms m)
  l0 : ml 0 = 1
  eh : py D y (vhp S) = mh • e
  el : ∀ a, py D y (vlab S a) = ml a • (w a • e + py D y (vlab S 0))
  eu : ∀ m, py D y (vU S m) = mu m • g m
  es : ∀ m, py D y (vS S m) = ms m • (py D y (vlab S 0) + g m)

variable {y : Fin D.n × Fin r → A} {w : Fin (N + 2) → A} {e : Fin r → A} {g : Fin M → Fin r → A}

theorem Shape.mn_eq (k : Shape D y w e g) (w1 : w 1 = 1) (a : Fin (N + 2)) (m : Fin M) :
    let f := py D y (vlab S 0)
    mn D σ τ ν y (.inl a) = k.ml a * k.mh * br f e σ ∧
    mn D σ τ ν y (.inr (.inl 0)) = k.ml 1 * br f e σ ∧
    mn D σ τ ν y (.inr (.inl 1)) = k.mh * br f e σ ∧
    mn D σ τ ν y (.inr (.inr (m, 0))) = k.mu m * br (g m) f (τ m) ∧
    mn D σ τ ν y (.inr (.inr (m, 1))) = k.mu m * k.ms m * br (g m) f (τ m) ∧
    mn D σ τ ν y (.inr (.inr (m, 2))) = k.ms m * br (g m) f (τ m) ∧
    mn D σ τ ν y (.inr (.inr (m, 3))) =
      k.mh * k.mu m * (Matrix.of fun i j ↦ frame e f g m i (ν m j)).det := by
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change br (py D y (vlab S a)) (py D y (vhp S)) σ = _
    rw [k.el, k.eh]; simp [br, f]; ring
  · change br f (py D y (vlab S 1)) σ = _
    rw [k.el, w1]; simp [br, f]; ring
  · change br f (py D y (vhp S)) σ = _
    rw [k.eh]; simp [br]; ring
  · change br (py D y (vU S m)) f (τ m) = _
    rw [k.eu]; simp [br]; ring
  · change br (py D y (vU S m)) (py D y (vS S m)) (τ m) = _
    rw [k.eu, k.es]; simp [br, f]; ring
  · change br (py D y (vS S m)) f (τ m) = _
    rw [k.es]; simp [br, f]; ring
  · have := minor_comb (frame e f g m) ![k.mh, 0, 0] ![0, 1, 0] ![0, 0, k.mu m] (ν m)
    have a1 : comb (frame e f g m) ![k.mh, 0, 0] = py D y (vhp S) := by
      rw [k.eh]; simp [comb_eq, frame]
    have a2 : comb (frame e f g m) ![0, 1, 0] = f := by simp [comb_eq, frame]
    have a3 : comb (frame e f g m) ![0, 0, k.mu m] = py D y (vU S m) := by
      rw [k.eu]; simp [comb_eq, frame]
    have d : det3 ![k.mh, 0, 0] ![0, 1, 0] ![0, 0, k.mu m] = k.mh * k.mu m := by simp [det3]
    rw [a1, a2, a3, d] at this
    exact this

theorem Shape.Gm_eq (k : Shape D y w e g) (w1 : w 1 = 1)
    (u : ∀ j, IsUnit (mn D σ τ ν y j)) :
    gw D σ y = w ∧ ge D σ y = e ∧ gg D τ y = g := by
  let f := py D y (vlab S 0)
  obtain ⟨n, hn⟩ := k.uh.exists_right_inv
  have hw : ∀ a, gw' D σ y a = w a * n := by
    intro a
    have E := k.mn_eq D σ τ ν w1 a
    have ua : IsUnit (br (py D y (vlab S a)) (py D y (vhp S)) σ) := u (.inl a)
    have num : br f (py D y (vlab S a)) σ =
        (w a * n) * br (py D y (vlab S a)) (py D y (vhp S)) σ := by
      rw [k.el, k.eh]
      simp [br, f]
      linear_combination (-(w a * k.ml a *
        (py D y (vlab S 0) σ.1 * e σ.2 - e σ.1 * py D y (vlab S 0) σ.2))) * hn
    change br f (py D y (vlab S a)) σ * _ = _
    rw [num, Ring.mul_inverse_cancel_right _ _ ua]
  have h1 : gw' D σ y 1 = n := by rw [hw, w1, one_mul]
  have n1 : IsUnit n := .of_mul_eq_one_right k.mh hn
  refine ⟨funext fun a ↦ ?_, ?_, funext fun m ↦ ?_⟩
  · unfold gw
    rw [hw, h1, Ring.mul_inverse_cancel_right _ _ n1]
  · unfold ge
    rw [h1, k.eh, smul_smul, mul_comm, hn, one_smul]
  · obtain ⟨c, hc⟩ := (k.uu m).exists_right_inv
    have E := k.mn_eq D σ τ ν w1 0 m
    have ub : IsUnit (br (py D y (vU S m)) (py D y (vS S m)) (τ m)) := u (.inr (.inr (m, 1)))
    have num : br (py D y (vS S m)) f (τ m) = c * br (py D y (vU S m)) (py D y (vS S m)) (τ m) := by
      rw [k.es, k.eu]
      simp [br, f]
      linear_combination (-(k.ms m *
        (g m (τ m).1 * py D y (vlab S 0) (τ m).2 - py D y (vlab S 0) (τ m).1 * g m (τ m).2))) * hc
    unfold gg gk
    change (br (py D y (vS S m)) f (τ m) * _) • _ = _
    rw [num, Ring.mul_inverse_cancel_right _ _ ub, k.eu, smul_smul, mul_comm, hc, one_smul]

/-- The value of `F` is a unit multiple of the combination. -/
theorem Fm_shape (x : Fin (N + 2) ⊕ Free D → A) (u : ∀ i, IsUnit (Fv D x i (D.t i))) (p : V S) :
    ∃ μ : A, IsUnit μ ∧ py D (Fm D x) p =
      μ • comb (frame (xe D x) (xf D x) (xg D x) (pl m0 p.1)) (co S (x ∘ .inl) p.1) := by
  refine ⟨_, (u (D.pt.symm p)).ringInverse, funext fun μ ↦ ?_⟩
  simp only [py, Fm, Fv, D.pt.apply_symm_apply, Pi.smul_apply, smul_eq_mul]

theorem Fm_lab0 (x : Fin (N + 2) ⊕ Free D → A) (w0 : x (.inl 0) = 0) :
    py D (Fm D x) (vlab S 0) = xf D x := by
  have c : Fv D x (D.pt.symm (vlab S 0)) = xf D x := by
    simp [Fv, comb_eq, co, frame, w0]
  have one : xf D x D.t0 = 1 := by simp [xf]
  funext μ
  simp only [py, Fm, c, D.ht0, one, Ring.inverse_one, one_mul]

theorem Fm_Shape (x : Fin (N + 2) ⊕ Free D → A) (u : ∀ i, IsUnit (Fv D x i (D.t i)))
    (w0 : x (.inl 0) = 0) :
    Nonempty (Shape D (Fm D x) (x ∘ .inl) (xe D x) (xg D x)) := by
  choose μ uμ eμ using Fm_shape D x u
  have f0 := Fm_lab0 D x w0
  have l0 : ∃ ml : Fin (N + 2) → A, (∀ a, IsUnit (ml a)) ∧ ml 0 = 1 ∧ ∀ a,
      py D (Fm D x) (vlab S a) = ml a • ((x ∘ .inl) a • xe D x + py D (Fm D x) (vlab S 0)) := by
    refine ⟨fun a ↦ if a = 0 then 1 else μ (vlab S a), fun a ↦ ?_, by simp, fun a ↦ ?_⟩
    · dsimp only
      split
      · exact isUnit_one
      · exact uμ _
    · dsimp only
      split
      · next h => simp [h, w0]
      · rw [f0, eμ (vlab S a)]
        simp [comb_eq, co, frame]
  obtain ⟨ml, ul, ml0, el⟩ := l0
  refine ⟨⟨μ (vhp S), ml, fun m ↦ μ (vU S m), fun m ↦ μ (vS S m), uμ _, ul, fun _ ↦ uμ _,
    fun _ ↦ uμ _, ml0, ?_, el, fun m ↦ ?_, fun m ↦ ?_⟩⟩
  · rw [eμ]; simp [comb_eq, co, frame]
  · rw [eμ]
    cases ho : (S.op m).1 <;> simp [comb_eq, co, gco, frame, pl, ho]
  · rw [eμ, f0]
    cases ho : (S.op m).1 <;> simp [comb_eq, co, gco, frame, pl, ho]

/-! ### Solutions of the collinearity equations -/

abbrev Pm : Fin D.n → Fin r → ℚ :=
  fun i ↦ (mv S v m0 D.e D.f D.g (D.pt i).1 (D.t i))⁻¹ • mv S v m0 D.e D.f D.g (D.pt i).1

/-- Three points of one plane with vanishing determinant give equations. -/
theorem collinear (p q s : V S) (m : Fin M) (ip : InPl m p.1) (iq : InPl m q.1)
    (is : InPl m s.1) (ne1 : p ≠ q) (ne2 : q ≠ s) (ne3 : p ≠ s)
    (d : det3 (co S v p.1) (co S v q.1) (co S v s.1) = 0) :
    Collinear3 (Pm D) (D.pt.symm p) (D.pt.symm q) (D.pt.symm s) := by
  refine ⟨D.pt.symm.injective.ne ne1, D.pt.symm.injective.ne ne2, D.pt.symm.injective.ne ne3,
    fun li ↦ dep_of_det3 (frame D.e D.f D.g m) d ?_⟩
  have := li_scale ![mv S v m0 D.e D.f D.g p.1 (D.t (D.pt.symm p)),
    mv S v m0 D.e D.f D.g q.1 (D.t (D.pt.symm q)), mv S v m0 D.e D.f D.g s.1 (D.t (D.pt.symm s))]
    (fun a ↦ by
      have hp := D.hmv (D.pt.symm p)
      have hq := D.hmv (D.pt.symm q)
      have hs := D.hmv (D.pt.symm s)
      rw [D.pt.apply_symm_apply] at hp hq hs
      fin_cases a
      · exact hp
      · exact hq
      · exact hs) li
  convert this using 1
  funext a
  have k : ∀ p : V S, InPl m p.1 → mv S v m0 D.e D.f D.g p.1 (D.t (D.pt.symm p)) •
      Pm D (D.pt.symm p) = comb (frame D.e D.f D.g m) (co S v p.1) := by
    intro p ip
    have hp := D.hmv (D.pt.symm p)
    simp only [Pm, D.pt.apply_symm_apply] at hp ⊢
    rw [smul_inv_smul₀ hp]
    exact comb_pl _ _ _ _ _ m0 m p.1 ip
  fin_cases a
  · exact (k p ip).symm
  · exact (k q iq).symm
  · exact (k s is).symm

variable [Algebra ℚ A]

theorem sol_coll (y : Fin D.n × Fin r → A) :
    Sol (collEqs (Pm D) D.t) A y ↔ (∀ i, y (i, D.t i) = 1) ∧
      ∀ i j k, Collinear3 (Pm D) i j k → Col (fun μ ↦ y (i, μ)) (fun μ ↦ y (j, μ))
        fun μ ↦ y (k, μ) := by
  have ev : ∀ (i j k : Fin D.n) (μ : Fin 3 → Fin r),
      aeval y (Matrix.det (Matrix.of fun a b : Fin 3 ↦
        (X (![i, j, k] a, μ b) : MvPolynomial (Fin D.n × Fin r) ℚ))) =
      (Matrix.of fun a b ↦
        ![fun μ ↦ y (i, μ), fun μ ↦ y (j, μ), fun μ ↦ y (k, μ)] a (μ b)).det := by
    intro i j k μ
    rw [AlgHom.map_det]
    congr 1
    ext a b
    fin_cases a <;> simp
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i j k c μ ↦ ?_⟩
    · simpa [sub_eq_zero] using h _ (.inl ⟨i, rfl⟩)
    · rw [← ev]
      exact h _ (.inr ⟨i, j, k, c, μ, rfl⟩)
  · rintro ⟨h1, h2⟩ f (⟨i, rfl⟩ | ⟨i, j, k, c, μ, rfl⟩)
    · simp [h1 i]
    · rw [ev]
      exact h2 i j k c μ

theorem F_sol (x : Fin (N + 2) ⊕ Free D → A) (h : Separated S v) (s : Scalar S (x ∘ .inl))
    (u : ∀ i, IsUnit (Fv D x i (D.t i))) : Sol (collEqs (Pm D) D.t) A (Fm D x) := by
  rw [sol_coll]
  refine ⟨fun i ↦ Ring.inverse_mul_cancel _ (u i), fun i j k c μ ↦ ?_⟩
  have inj : Function.Injective ![i, j, k] := by
    intro a b e
    obtain ⟨ij, jk, ik, -⟩ := c
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  obtain ⟨m, ip, d⟩ := D.dep ![i, j, k] inj (fun li ↦ c.2.2.2 (by
    convert li using 1
    funext a; fin_cases a <;> rfl))
  have i0 : InPl m (D.pt i).1 := ip 0
  have i1 : InPl m (D.pt j).1 := ip 1
  have i2 : InPl m (D.pt k).1 := ip 2
  have z := key h s m (D.pt i).1 (D.pt j).1 (D.pt k).1 (D.pt i).2 (D.pt j).2 (D.pt k).2 i0 i1 i2
    (fun e ↦ c.1 (D.pt.injective (Subtype.ext e)))
    (fun e ↦ c.2.1 (D.pt.injective (Subtype.ext e)))
    (fun e ↦ c.2.2.1 (D.pt.injective (Subtype.ext e))) d
  have row : ∀ q : Fin D.n, InPl m (D.pt q).1 → (fun μ ↦ Fm D x (q, μ)) =
      comb (frame (xe D x) (xf D x) (xg D x) m)
        (Ring.inverse (Fv D x q (D.t q)) • co S (x ∘ .inl) (D.pt q).1) := by
    intro q iq
    funext μ
    have : Fv D x q = comb (frame (xe D x) (xf D x) (xg D x) m) (co S (x ∘ .inl) (D.pt q).1) :=
      comb_pl _ _ _ _ _ m0 m _ iq
    simp only [Fm]
    conv_lhs => arg 2; rw [this]
    simp [comb_eq]
    ring
  rw [row i i0, row j i1, row k i2, minor_comb]
  refine mul_eq_zero_of_left ?_ _
  unfold det3 at z ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (Ring.inverse (Fv D x i (D.t i)) * Ring.inverse (Fv D x j (D.t j)) *
    Ring.inverse (Fv D x k (D.t k))) * z

/-- Solutions of the collinearity equations come from the scalar system. -/
theorem G_sol (h : Separated S v) (y : Fin D.n × Fin r → A)
    (hy : Sol (collEqs (Pm D) D.t) A y) (u : ∀ j, IsUnit (mn D σ τ ν y j)) :
    Scalar S (gw D σ y) ∧ ∀ p : V S, ∃ μ : A, py D y p =
      μ • comb (frame (ge D σ y) (py D y (vlab S 0)) (gg D τ y) (pl m0 p.1))
        (co S (gw D σ y) p.1) := by
  rw [sol_coll] at hy
  have v0 : v 0 = 0 := ((sol_iff S v).mp h.sol).zero
  have v1 : v 1 = 1 := ((sol_iff S v).mp h.sol).one
  have norm : ∀ p : V S, ∃ ρ, py D y p ρ = 1 := fun p ↦ ⟨_, hy.1 (D.pt.symm p)⟩
  have line : ∀ (p q s : V S) (m : Fin M), InPl m p.1 → InPl m q.1 → InPl m s.1 → p ≠ q →
      q ≠ s → p ≠ s → det3 (co S v p.1) (co S v q.1) (co S v s.1) = 0 →
      Col (py D y p) (py D y q) (py D y s) := fun p q s m ip iq is ne1 ne2 ne3 d ↦
    hy.2 _ _ _ (collinear D p q s m ip iq is ne1 ne2 ne3 d)
  set f := py D y (vlab S 0) with hf
  set w := gw D σ y with hw
  set e := ge D σ y with he
  set g := gg D τ y with hg
  have ua : ∀ a, IsUnit (br (py D y (vlab S a)) (py D y (vhp S)) σ) := fun a ↦ u (.inl a)
  have u10 : IsUnit (br f (py D y (vlab S 1)) σ) := u (.inr (.inl 0))
  have ufh : IsUnit (br f (py D y (vhp S)) σ) := u (.inr (.inl 1))
  have u1 : IsUnit (gw' D σ y 1) := u10.mul (ua 1).ringInverse
  obtain ⟨n, hn⟩ := u1.exists_left_inv
  have un : IsUnit n := .of_mul_eq_one _ hn
  have w0 : w 0 = 0 := by
    have : br f f σ = 0 := by simp [br]
    change br f f σ * _ * _ = 0
    rw [this, zero_mul, zero_mul]
  have w1 : w 1 = 1 := Ring.mul_inverse_cancel _ u1
  have eH : py D y (vhp S) = n • e := by
    change _ = n • (gw' D σ y 1 • py D y (vhp S))
    rw [smul_smul, hn, one_smul]
  have el : ∀ a, ∃ μ : A, IsUnit μ ∧ py D y (vlab S a) = μ • (w a • e + f) := by
    intro a
    by_cases a0 : a = 0
    · subst a0
      exact ⟨1, isUnit_one, by rw [w0, zero_smul, zero_add, one_smul]⟩
    have l := line (vlab S 0) (vhp S) (vlab S a) m0 trivial trivial trivial
      (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff])
      (by simpa [Subtype.ext_iff] using Ne.symm a0) (det3_scalar rfl rfl rfl)
    have k := span_br l σ ufh
    refine ⟨_, ufh.ringInverse.mul (ua a), funext fun ρ ↦ ?_⟩
    have kρ := congrFun k ρ
    have ib := Ring.mul_inverse_cancel _ (ua a)
    have we : w a = br f (py D y (vlab S a)) σ *
        Ring.inverse (br (py D y (vlab S a)) (py D y (vhp S)) σ) * n := by
      change gw' D σ y a * Ring.inverse (gw' D σ y 1) = _
      rw [inverse_eq_of_mul u1 hn]
      rfl
    have eρ : e ρ = gw' D σ y 1 * py D y (vhp S) ρ := rfl
    simp only [← hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at kρ ⊢
    rw [kρ, we, eρ]
    linear_combination (-(Ring.inverse (br f (py D y (vhp S)) σ) *
        br f (py D y (vlab S a)) σ * py D y (vhp S) ρ *
        (br (py D y (vlab S a)) (py D y (vhp S)) σ *
          Ring.inverse (br (py D y (vlab S a)) (py D y (vhp S)) σ)) * hn)) -
      Ring.inverse (br f (py D y (vhp S)) σ) * br f (py D y (vlab S a)) σ *
        py D y (vhp S) ρ * ib
  choose ml uml eml using el
  have gad : ∀ m, (∀ (k : Fin 5) (hk : k = 4 → (S.op m).1 = false), ∃ μ : A,
        py D y (vgad S m k hk) = μ • comb (frame e f g m) (co S w (gad m k))) ∧
      ((S.op m).1 = true → w (S.op m).2.1 + w (S.op m).2.2.1 = w (S.op m).2.2.2) ∧
      ((S.op m).1 = false → w (S.op m).2.1 * w (S.op m).2.2.1 = w (S.op m).2.2.2) := by
    intro m
    have um0 : IsUnit (br (py D y (vU S m)) f (τ m)) := u (.inr (.inr (m, 0)))
    have um1 : IsUnit (br (py D y (vU S m)) (py D y (vS S m)) (τ m)) := u (.inr (.inr (m, 1)))
    have um2 : IsUnit (br (py D y (vS S m)) f (τ m)) := u (.inr (.inr (m, 2)))
    have um3 : IsUnit (Matrix.of fun i j ↦
        ![py D y (vhp S), f, py D y (vU S m)] i (ν m j)).det := u (.inr (.inr (m, 3)))
    have uk : IsUnit (gk D τ y m) := um2.mul um1.ringInverse
    obtain ⟨c, hc⟩ := uk.exists_left_inv
    have uc : IsUnit c := .of_mul_eq_one _ hc
    have eg : g m = gk D τ y m • py D y (vU S m) := rfl
    have eU : py D y (vU S m) = c • g m := by rw [eg, smul_smul, hc, one_smul]
    have v0' : co S v (lab 0) = ![0, 1, 0] := by simp [co, v0]
    have lS := line (vU S m) (vlab S 0) (vS S m) m rfl trivial rfl (by simp [Subtype.ext_iff])
      (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff]) (by
        change det3 (co S v (gad m 0)) (co S v (lab 0)) (co S v (gad m 1)) = 0
        rw [v0']
        cases ho : (S.op m).1 <;> simp [co, gco, det3, ho])
    obtain ⟨β, uβ, eS⟩ : ∃ β : A, IsUnit β ∧ py D y (vS S m) = β • (f + g m) := by
      refine ⟨_, um0.ringInverse.mul um1, ?_⟩
      have k := span_br lS (τ m) um0
      rw [← hf] at k
      refine k.trans (funext fun ρ ↦ ?_)
      have i := Ring.mul_inverse_cancel _ um1
      simp only [eg, gk, ← hf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(Ring.inverse (br (py D y (vU S m)) f (τ m)) *
        br (py D y (vS S m)) f (τ m) * py D y (vU S m) ρ)) * i
    have uframe : IsUnit (Matrix.of fun i j ↦ frame e f g m i (ν m j)).det := by
      let b : Fin 3 → Fin r → A := ![py D y (vhp S), f, py D y (vU S m)]
      have a1 : comb b ![gw' D σ y 1, 0, 0] = e := by simp [comb_eq, b, he, ge]
      have a2 : comb b ![0, 1, 0] = f := by simp [comb_eq, b]
      have a3 : comb b ![0, 0, gk D τ y m] = g m := by simp [comb_eq, b, eg]
      have d : det3 ![gw' D σ y 1, 0, 0] ![0, 1, 0] ![0, 0, gk D τ y m] =
          gw' D σ y 1 * gk D τ y m := by simp [det3]
      have := minor_comb b ![gw' D σ y 1, 0, 0] ![0, 1, 0] ![0, 0, gk D τ y m] (ν m)
      rw [a1, a2, a3, d] at this
      change IsUnit (Matrix.of fun i j ↦ ![e, f, g m] i (ν m j)).det
      rw [this]
      exact (u1.mul uk).mul um3
    obtain ⟨φ, dual⟩ := exists_dual uframe
    have cH : py D y (vhp S) = n • comb (frame e f g m) ![1, 0, 0] := by
      rw [eH]; simp [comb_eq, frame]
    have cU : py D y (vU S m) = c • comb (frame e f g m) ![0, 0, 1] := by
      rw [eU]; simp [comb_eq, frame]
    have cS : py D y (vS S m) = β • comb (frame e f g m) ![0, 1, 1] := by
      rw [eS]; simp [comb_eq, frame]
    have cl : ∀ a, py D y (vlab S a) = ml a • comb (frame e f g m) ![w a, 1, 0] := by
      intro a; rw [eml a]; simp [comb_eq, frame]
    have sv := (sol_iff S v).mp h.sol
    have opa := h.add m
    have opm := h.mul m
    by_cases ho : (S.op m).1 = false
    · have cv := sv.mul m ho
      have na := (opm ho).1
      have nb := (opm ho).2.1
      have vT : (S.op m).1 = false := ho
      let T := vgad S m 2 fun e ↦ absurd e (by decide)
      let J := vgad S m 3 fun e ↦ absurd e (by decide)
      let K := vgad S m 4 fun _ ↦ ho
      have line' : ∀ p q s : V S, InPl m p.1 → InPl m q.1 → InPl m s.1 → p.1 ≠ q.1 →
          q.1 ≠ s.1 → p.1 ≠ s.1 → det3 (co S v p.1) (co S v q.1) (co S v s.1) = 0 →
          Col (py D y p) (py D y q) (py D y s) := fun p q s ip iq is n1 n2 n3 d ↦
        line p q s m ip iq is (fun k ↦ n1 (congrArg _ k)) (fun k ↦ n2 (congrArg _ k))
          (fun k ↦ n3 (congrArg _ k)) d
      have l1 : Col (py D y (vU S m)) (py D y J) (py D y (vhp S)) :=
        line' _ _ _ rfl rfl trivial (by simp [J]) (by simp [J]) (by simp)
          (by simp [J, co, gco, det3, ho])
      have l2 : Col (py D y (vS S m)) (py D y J) (py D y (vlab S 1)) :=
        line' _ _ _ rfl rfl trivial (by simp [J]) (by simp [J]) (by simp)
          (by simp [J, co, gco, det3, ho, v1])
      have l3 : Col (py D y (vU S m)) (py D y K) (py D y (vhp S)) :=
        line' _ _ _ rfl rfl trivial (by simp [K]) (by simp [K]) (by simp)
          (by simp [K, co, gco, det3, ho])
      have l4 : Col (py D y (vS S m)) (py D y K) (py D y (vlab S (S.op m).2.2.1)) :=
        line' _ _ _ rfl rfl trivial (by simp [K]) (by simp [K]) (by simp)
          (by simp [K, co, gco, det3, ho])
      have l5 : Col (py D y (vU S m)) (py D y (vS S m)) (py D y T) :=
        line' _ _ _ rfl rfl rfl (by simp) (by simp [T]) (by simp [T])
          (by simp [T, co, gco, det3, ho])
      have l6 : Col (py D y T) (py D y J) (py D y (vlab S (S.op m).2.1)) :=
        line' _ _ _ rfl rfl trivial (by simp [T, J]) (by simp [J]) (by simp [T])
          (by simp [T, J, co, gco, det3, ho])
      have l7 : Col (py D y T) (py D y K) (py D y (vlab S (S.op m).2.2.2)) :=
        line' _ _ _ rfl rfl trivial (by simp [T, K]) (by simp [K]) (by simp [T])
          (by simp [T, K, co, gco, det3, ho, ← cv])
      have e1 : py D y (vlab S 1) = ml 1 • comb (frame e f g m) ![1, 1, 0] := by rw [cl 1, w1]
      obtain ⟨⟨sT, eT⟩, ⟨sJ, eJ⟩, ⟨sK, eK⟩, eq⟩ := mul_gadget dual cH un cU uc cS uβ
        (cl (S.op m).2.1) (uml _) (cl (S.op m).2.2.1) (uml _) (cl (S.op m).2.2.2) (uml _) e1
        (uml 1) l1 l2 l3 l4 l5 l6 l7 (norm T) (norm J) (norm K)
      refine ⟨fun k hk ↦ ?_, fun k ↦ (Bool.false_ne_true (ho.symm.trans k)).elim, fun _ ↦ eq⟩
      fin_cases k
      · exact ⟨c, by simpa [co, gco, ho] using cU⟩
      · exact ⟨β, by simpa [co, gco, ho] using cS⟩
      · exact ⟨sT, by simpa [co, gco, ho, T] using eT⟩
      · exact ⟨sJ, by simpa [co, gco, ho, J] using eJ⟩
      · exact ⟨sK, by simpa [co, gco, ho, K] using eK⟩
    · rw [Bool.not_eq_false] at ho
      have cv := sv.add m ho
      let T := vgad S m 2 fun e ↦ absurd e (by decide)
      let J := vgad S m 3 fun e ↦ absurd e (by decide)
      have line' : ∀ p q s : V S, InPl m p.1 → InPl m q.1 → InPl m s.1 → p.1 ≠ q.1 →
          q.1 ≠ s.1 → p.1 ≠ s.1 → det3 (co S v p.1) (co S v q.1) (co S v s.1) = 0 →
          Col (py D y p) (py D y q) (py D y s) := fun p q s ip iq is n1 n2 n3 d ↦
        line p q s m ip iq is (fun k ↦ n1 (congrArg _ k)) (fun k ↦ n2 (congrArg _ k))
          (fun k ↦ n3 (congrArg _ k)) d
      have l1 : Col (py D y (vS S m)) (py D y (vhp S)) (py D y T) :=
        line' _ _ _ rfl trivial rfl (by simp) (by simp [T]) (by simp [T])
          (by simp [T, co, gco, det3, ho])
      have l2 : Col (py D y (vU S m)) (py D y T) (py D y (vlab S (S.op m).2.1)) :=
        line' _ _ _ rfl rfl trivial (by simp [T]) (by simp [T]) (by simp)
          (by simp [T, co, gco, det3, ho])
      have l3 : Col (py D y (vU S m)) (py D y J) (py D y (vhp S)) :=
        line' _ _ _ rfl rfl trivial (by simp [J]) (by simp [J]) (by simp)
          (by simp [J, co, gco, det3, ho])
      have l4 : Col (py D y (vS S m)) (py D y J) (py D y (vlab S (S.op m).2.2.1)) :=
        line' _ _ _ rfl rfl trivial (by simp [J]) (by simp [J]) (by simp)
          (by simp [J, co, gco, det3, ho])
      have l5 : Col (py D y T) (py D y J) (py D y (vlab S (S.op m).2.2.2)) :=
        line' _ _ _ rfl rfl trivial (by simp [T, J]) (by simp [J]) (by simp [T])
          (by simp [T, J, co, gco, det3, ho, ← cv])
      obtain ⟨⟨sT, eT⟩, ⟨sJ, eJ⟩, eq⟩ := add_gadget dual cH un cU uc cS uβ
        (cl (S.op m).2.1) (uml _) (cl (S.op m).2.2.1) (uml _) (cl (S.op m).2.2.2) (uml _)
        l1 l2 l3 l4 l5 (norm T) (norm J)
      refine ⟨fun k hk ↦ ?_, fun _ ↦ eq, fun k ↦ (Bool.false_ne_true (k.symm.trans ho)).elim⟩
      have k4 : k ≠ 4 := fun e ↦ by simp [hk e] at ho
      fin_cases k
      · exact ⟨c, by simpa [co, gco, ho] using cU⟩
      · exact ⟨β, by simpa [co, gco, ho] using cS⟩
      · exact ⟨sT, by simpa [co, gco, ho, T] using eT⟩
      · exact ⟨sJ, by simpa [co, gco, ho, J] using eJ⟩
      · exact absurd rfl k4
  refine ⟨⟨w0, w1, fun m ↦ (gad m).2.1, fun m ↦ (gad m).2.2⟩, ?_⟩
  rintro ⟨_ | a | ⟨m, k⟩, vp⟩
  · exact ⟨n, by rw [eH]; simp [comb_eq, co, frame]⟩
  · exact ⟨ml a, by rw [eml a]; simp [comb_eq, co, frame]⟩
  · exact (gad m).1 k vp

end Maps

end Threshold.Geo

namespace Threshold
open Geo

theorem geometry {r : ℕ} (hr : 3 ≤ r) : Geometry r := by
  intro N M S v h hM hrM
  let m0 : Fin M := ⟨0, hM⟩
  obtain ⟨D⟩ := exists_data h m0 hr hrM
  have sv := (sol_iff S v).mp h.sol
  choose σ hσ using exists_br (x := D.f) (y := D.e) (by
    have := (D.li m0).comp ![1, 0] (by decide)
    convert this using 1
    funext a; fin_cases a <;> rfl)
  choose τ hτ using fun m ↦ exists_br (x := D.g m) (y := D.f) (by
    have := (D.li m).comp ![2, 1] (by decide)
    convert this using 1
    funext a; fin_cases a <;> rfl)
  choose ν hν using fun m ↦ exists_minor3 (D.li m)
  let c : Free D → ℚ := Sum.elim D.e (Sum.elim (fun q ↦ D.g q.1 q.2) fun μ ↦ D.f μ.1)
  let x0 : Fin (N + 2) ⊕ Free D → ℚ := Sum.elim v c
  have f0 : xf D x0 = D.f := by
    funext μ
    unfold xf
    split
    · next k => rw [k, D.hf]
    · rfl
  have F0 : ∀ i, Fv D x0 i = mv S v m0 D.e D.f D.g (D.pt i).1 := by
    intro i
    unfold Fv
    rw [f0]
    rfl
  have u0 : ∀ i, IsUnit (Fv D x0 i (D.t i)) := fun i ↦ by
    rw [F0]; exact (D.hmv i).isUnit
  have y0 : Fm D x0 = fun q ↦ Pm D q.1 q.2 := by
    funext q
    simp only [Fm, F0, Ring.inverse_eq_inv', Pm, Pi.smul_apply, smul_eq_mul]
  have h' : Sol (collEqs (Pm D) D.t) ℚ fun q ↦ Pm D q.1 q.2 :=
    y0 ▸ F_sol D x0 h sv u0
  -- the two units
  let δ : MvPolynomial (Fin (N + 2) ⊕ Free D) ℚ := ∏ i, Fv D (fun j ↦ X j) i (D.t i)
  let δ' : MvPolynomial (Fin D.n × Fin r) ℚ := ∏ j, mn D σ τ ν (fun q ↦ X q) j
  have evδ : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (x : Fin (N + 2) ⊕ Free D → A),
      aeval x δ = ∏ i, Fv D x i (D.t i) := by
    intro A _ _ x
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have k := congrFun (map_Fv D (aeval x : MvPolynomial _ ℚ →ₐ[ℚ] A).toRingHom
      (fun j ↦ X j) i) (D.t i)
    have e : ⇑(aeval x : MvPolynomial _ ℚ →ₐ[ℚ] A).toRingHom ∘ (fun j ↦ X j) = x := by
      funext j; simp
    rw [e] at k
    exact k
  have evδ' : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (y : Fin D.n × Fin r → A),
      aeval y δ' = ∏ j, mn D σ τ ν y j := by
    intro A _ _ y
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have k := map_mn D σ τ ν (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] A).toRingHom (fun q ↦ X q) j
    have e : ⇑(aeval y : MvPolynomial _ ℚ →ₐ[ℚ] A).toRingHom ∘ (fun q ↦ X q) = y := by
      funext q; simp
    rw [e] at k
    exact k
  have uδ : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (x : Fin (N + 2) ⊕ Free D → A),
      IsUnit (aeval x δ) → ∀ i, IsUnit (Fv D x i (D.t i)) := by
    intro A _ _ x u
    rw [evδ, IsUnit.prod_univ_iff] at u
    exact u
  have uδ' : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (y : Fin D.n × Fin r → A),
      IsUnit (aeval y δ') → ∀ j, IsUnit (mn D σ τ ν y j) := by
    intro A _ _ y u
    rw [evδ', IsUnit.prod_univ_iff] at u
    exact u
  -- the minors at the mark
  have mark : ∀ j, mn D σ τ ν (Fm D x0) j ≠ 0 := by
    obtain ⟨k⟩ := Fm_Shape D x0 u0 sv.zero
    have f1 : py D (Fm D x0) (vlab S 0) = D.f := (Fm_lab0 D x0 sv.zero).trans f0
    have E := fun a m ↦ k.mn_eq D σ τ ν sv.one a m
    simp only [f1] at E
    have ef : br D.f D.e σ ≠ 0 := hσ
    have nh := k.uh.ne_zero
    rintro (a | j | ⟨m, j⟩)
    · rw [(E a m0).1]
      exact mul_ne_zero (mul_ne_zero (k.ul a).ne_zero nh) ef
    · fin_cases j
      · change mn D σ τ ν (Fm D x0) (.inr (.inl 0)) ≠ 0
        rw [(E 0 m0).2.1]
        exact mul_ne_zero (k.ul 1).ne_zero ef
      · change mn D σ τ ν (Fm D x0) (.inr (.inl 1)) ≠ 0
        rw [(E 0 m0).2.2.1]
        exact mul_ne_zero nh ef
    · have nu := (k.uu m).ne_zero
      have ns := (k.us m).ne_zero
      fin_cases j
      · change mn D σ τ ν (Fm D x0) (.inr (.inr (m, 0))) ≠ 0
        rw [(E 0 m).2.2.2.1]
        exact mul_ne_zero nu (hτ m)
      · change mn D σ τ ν (Fm D x0) (.inr (.inr (m, 1))) ≠ 0
        rw [(E 0 m).2.2.2.2.1]
        exact mul_ne_zero (mul_ne_zero nu ns) (hτ m)
      · change mn D σ τ ν (Fm D x0) (.inr (.inr (m, 2))) ≠ 0
        rw [(E 0 m).2.2.2.2.2.1]
        exact mul_ne_zero ns (hτ m)
      · change mn D σ τ ν (Fm D x0) (.inr (.inr (m, 3))) ≠ 0
        rw [(E 0 m).2.2.2.2.2.2]
        exact mul_ne_zero (mul_ne_zero nh nu) (hν m)
  refine ⟨D.n, Fintype.card (Free D), Pm D, D.t, h', ?_, D.cfg, ?_⟩
  · exact Fin.pos (D.pt.symm (vhp S))
  refine locIso_of_maps (E := opEqs S) (E' := collEqs (Pm D) D.t) (ρ := Free D) δ δ'
    (fun A _ _ x ↦ Fm D x) (fun A _ _ y ↦ Gm D σ τ y) ?_ ?_ ?_ ?_ h.sol h' c ?_ ?_ ?_
  · intro A _ _ x hx u uF
    have s := (sol_iff S _).mp hx
    have ux := uδ x u
    refine ⟨F_sol D x h s ux, ?_⟩
    obtain ⟨k⟩ := Fm_Shape D x ux s.zero
    obtain ⟨e1, e2, e3⟩ := k.Gm_eq D σ τ ν s.one (uδ' _ uF)
    funext q
    rcases q with a | μ | ⟨m, μ⟩ | μ
    · exact congrFun e1 a
    · exact congrFun e2 μ
    · exact congrFun (congrFun e3 m) μ
    · change py D (Fm D x) (vlab S 0) μ.1 = _
      rw [Fm_lab0 D x s.zero]
      exact dite_eq_right μ.2
  · intro A _ _ y hy u _
    obtain ⟨s, pts⟩ := G_sol D σ τ ν h y hy (uδ' y u)
    refine ⟨(sol_iff S _).mpr s, ?_⟩
    have hf : xf D (Gm D σ τ y) = py D y (vlab S 0) := by
      funext μ
      unfold xf
      split
      · next k =>
        have one := ((sol_coll D y).mp hy).1 (D.pt.symm (vlab S 0))
        rw [D.ht0] at one
        rw [k]; exact one.symm
      · rfl
    funext ⟨i, μ⟩
    obtain ⟨a, ha⟩ := pts (D.pt i)
    have row : ∀ ρ, y (i, ρ) = a * Fv D (Gm D σ τ y) i ρ := by
      intro ρ
      have := congrFun ha ρ
      simp only [py, D.pt.symm_apply_apply] at this
      unfold Fv
      rw [hf]
      exact this
    have one : a * Fv D (Gm D σ τ y) i (D.t i) = 1 := by
      rw [← row]; exact ((sol_coll D y).mp hy).1 i
    have ub : IsUnit (Fv D (Gm D σ τ y) i (D.t i)) := .of_mul_eq_one_right _ one
    change Ring.inverse _ * _ = _
    rw [inverse_eq_of_mul ub one, row]
  · intro A B _ _ _ _ φ x u
    exact map_Fm D φ.toRingHom x (uδ x u)
  · intro A B _ _ _ _ φ y u
    exact map_Gm D σ τ ν φ.toRingHom y (uδ' y u)
  · rw [evδ]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (u0 i).ne_zero
  · rw [← y0, evδ']
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ mark j
  · exact y0

end Threshold
