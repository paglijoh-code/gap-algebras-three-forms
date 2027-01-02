import Threshold.Free
import Threshold.Kill
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Near the mark the pulled back law equations define the collinearity scheme times an affine
space. After the frames are removed the Jacobi identity splits by labels into a rational linear
system and one free number for each collinear triple of points. -/

open MvPolynomial Matrix

namespace Threshold

namespace Res

variable {n r : ℕ}

/-! ### Small facts -/

theorem map_ringInverse {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {a : A}
    (h : IsUnit a) : φ (Ring.inverse a) = Ring.inverse (φ a) := by
  obtain ⟨u, rfl⟩ := h
  have : φ (u : A) = (Units.map (φ : A →* B) u : B) := rfl
  rw [this, Ring.inverse_unit, Ring.inverse_unit]
  rfl

theorem map_inv {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B]
    (φ : A →+* B) (M : Matrix ι ι A) (h : IsUnit M.det) : M⁻¹.map φ = (M.map φ)⁻¹ := by
  have e := RingHom.map_adjugate φ M
  have d := RingHom.map_det φ M
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at e
  rw [RingHom.mapMatrix_apply] at d
  rw [Matrix.inv_def, Matrix.inv_def, ← d, ← map_ringInverse φ h, ← e]
  ext i j
  simp

/-- A row relation between the rows of a square matrix is killed by the determinant. -/
theorem det_mul_rel {A : Type} [CommRing A] (M : Matrix (Fin 3) (Fin 3) A) (c : Fin 3 → A)
    (h : ∀ y, ∑ x, c x * M x y = 0) (i) : M.det * c i = 0 := by
  have h0 : c ᵥ* M = 0 := funext h
  have := congrArg (· ᵥ* M.adjugate) h0
  simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at this
  exact congrFun this i

/-- The minor of two points in the rows `q`. -/
def mn {A : Type} [CommRing A] (p : Fin n → Fin r → A) (q : Fin r × Fin r) (i j : Fin n) : A :=
  p i q.1 * p j q.2 - p i q.2 * p j q.1

/-- The minor of three points in the rows `ν`. -/
def mn3 {A : Type} [CommRing A] (p : Fin n → Fin r → A) (i j k : Fin n) (ν : Fin 3 → Fin r) : A :=
  Matrix.det (Matrix.of fun x y : Fin 3 ↦ p (![i, j, k] x) (ν y))

theorem map_mn {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin n → Fin r → A)
    (q i j) : φ (mn p q i j) = mn (fun i ν ↦ φ (p i ν)) q i j := by simp [mn]

theorem map_mn3 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Fin n → Fin r → A)
    (i j k ν) : φ (mn3 p i j k ν) = mn3 (fun i ν ↦ φ (p i ν)) i j k ν := by
  rw [mn3, RingHom.map_det]; rfl

theorem two_zero {A : Type} [CommRing A] {p : Fin n → Fin r → A} {q : Fin r × Fin r} {i j : Fin n}
    (hm : IsUnit (mn p q i j)) {a b : A} (h : ∀ ν, a * p i ν + b * p j ν = 0) : a = 0 ∧ b = 0 := by
  have h1 := h q.1
  have h2 := h q.2
  constructor
  · refine hm.mul_left_eq_zero.mp ?_
    unfold mn; linear_combination p j q.2 * h1 - p j q.1 * h2
  · refine hm.mul_left_eq_zero.mp ?_
    unfold mn; linear_combination p i q.1 * h2 - p i q.2 * h1

/-- Independent points have a nonzero minor. -/
theorem exists_mn3 (p : Fin n → Fin r → ℚ) (i j k : Fin n)
    (h : LinearIndependent ℚ ![p i, p j, p k]) : ∃ ν, mn3 p i j k ν ≠ 0 := by
  let M : Matrix (Fin 3) (Fin r) ℚ := Matrix.of fun x ν ↦ p (![i, j, k] x) ν
  have hM : LinearIndependent ℚ M.row := by
    have : M.row = ![p i, p j, p k] := by
      ext x ν; fin_cases x <;> rfl
    rw [this]; exact h
  have top : Submodule.span ℚ (Set.range M.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank_eq_finrank_span_cols, hM.rank_matrix, Module.finrank_fintype_fun_eq_card]
  obtain ⟨κ, a, -, hs, hi⟩ := exists_linearIndependent' ℚ M.col
  rw [top] at hs
  let B := Module.Basis.mk hi hs.ge
  have : Finite κ := Module.Finite.finite_basis B
  have := Fintype.ofFinite κ
  have card : Fintype.card κ = 3 := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨a ∘ e, ?_⟩
  have : LinearIndependent ℚ (Matrix.of fun x y : Fin 3 ↦ p (![i, j, k] x) ((a ∘ e) y)).col :=
    hi.comp e e.injective
  rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det] at this
  exact this.ne_zero

/-! ### Rational linear systems -/

theorem ratSys {e T : Type} [Fintype e] [Fintype T] [DecidableEq e] [DecidableEq T]
    (E : Matrix e T ℚ) :
    ∃ (m : ℕ) (K : Matrix T (Fin m) ℚ) (R : Matrix (Fin m) T ℚ) (Q : Matrix T e ℚ),
      E * K = 0 ∧ R * K = 1 ∧ K * R = 1 + Q * E := by
  let f := Matrix.toLin' E
  let V := LinearMap.ker f
  let B := Module.finBasis ℚ V
  obtain ⟨pr, hpr⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have pv : ∀ v : V, pr v = v := fun v ↦ congrArg (fun g : V →ₗ[ℚ] V ↦ g v) hpr
  let k : (Fin (Module.finrank ℚ V) → ℚ) →ₗ[ℚ] (T → ℚ) := V.subtype ∘ₗ B.equivFun.symm.toLinearMap
  let R : (T → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ V) → ℚ) := B.equivFun.toLinearMap ∘ₗ pr
  have kill : V ≤ LinearMap.ker (k ∘ₗ R - LinearMap.id) := by
    intro v hv
    have := pv ⟨v, hv⟩
    simp only at this
    simp [k, R, this, -Module.Basis.equivFun_symm_apply, -Module.Basis.equivFun_apply]
  obtain ⟨q, hq⟩ := LinearMap.exists_extend
    (V.liftQ _ kill ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  have fac : q ∘ₗ f = k ∘ₗ R - LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    have h1 := congrArg (fun g : LinearMap.range f →ₗ[ℚ] (T → ℚ) ↦ g ⟨f v, v, rfl⟩) hq
    have h2 : f.quotKerEquivRange.symm ⟨f v, v, rfl⟩ = Submodule.Quotient.mk v :=
      f.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext (by simp))
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, h2] at h1
    exact h1
  refine ⟨_, LinearMap.toMatrix' k, LinearMap.toMatrix' R, LinearMap.toMatrix' q, ?_, ?_, ?_⟩
  · have : f ∘ₗ k = 0 := by
      refine LinearMap.ext fun v ↦ ?_
      exact LinearMap.mem_ker.mp (B.equivFun.symm v).2
    have := congrArg LinearMap.toMatrix' this
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', map_zero] at this
  · have : R ∘ₗ k = LinearMap.id := by
      refine LinearMap.ext fun v ↦ ?_
      change B.equivFun (pr (B.equivFun.symm v : V)) = v
      rw [pv, LinearEquiv.apply_symm_apply]
    have := congrArg LinearMap.toMatrix' this
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at this
  · have := congrArg LinearMap.toMatrix' fac
    rw [LinearMap.toMatrix'_comp, map_sub, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id,
      LinearMap.toMatrix'_toLin'] at this
    rw [this]; abel

/-- Three points with distinct labels. -/
def Distinct (u v t : Ix n) : Prop := u.1 ≠ v.1 ∧ v.1 ≠ t.1 ∧ u.1 ≠ t.1

instance (u v t : Ix n) : Decidable (Distinct u v t) := by unfold Distinct; infer_instance

abbrev Tri (n : ℕ) := Ix n × Ix n × Ix n

/-- The equations of the linear system, each a sum of unknowns. -/
def terms (i : Tri n × Fin 3) : List (Tri n) :=
  let u := i.1.1
  let v := i.1.2.1
  let t := i.1.2.2
  if i.2 = 0 then (if u = v then [(u, u, t)] else [(u, v, t), (v, u, t)])
  else if i.2 = 1 then
    (if Distinct u v t then [(u, v, t)] else
      if u.1 = v.1 then (if t.1 = u.1 then [(v, t, u), (t, u, v), (u, v, t)] else [(u, v, t)])
      else [])
  else (if u.1 = v.1 ∧ t.1 ≠ u.1 then [(v, t, u), (t, u, v)] else [])

def Lin {A : Type} [CommRing A] (b : Tri n → A) : Prop := ∀ i, ((terms i).map b).sum = 0

/-- The matrix `M` with values in `A`. -/
noncomputable def mA {a b : Type} (A : Type) [CommRing A] [Algebra ℚ A] (M : Matrix a b ℚ) :
    Matrix a b A := M.map (algebraMap ℚ A)

/-- Solutions of the linear system are parametrized by `A ^ m` in every ring. -/
structure Split (n m : ℕ) (K : Matrix (Tri n) (Fin m) ℚ) (R : Matrix (Fin m) (Tri n) ℚ) :
    Prop where
  sol : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Fin m → A),
    Lin (mA A K *ᵥ a) ∧ mA A R *ᵥ (mA A K *ᵥ a) = a
  span : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (b : Tri n → A), Lin b →
    mA A K *ᵥ (mA A R *ᵥ b) = b

theorem exists_split (n : ℕ) : ∃ m K R, Split n m K R := by
  classical
  let E : Matrix (Tri n × Fin 3) (Tri n) ℚ :=
    Matrix.of fun i c ↦ ((terms i).map (Pi.single c 1)).sum
  obtain ⟨m, K, R, Q, h1, h2, h3⟩ := ratSys E
  have key : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (b : Tri n → A) (i),
      (mA A E *ᵥ b) i = ((terms i).map b).sum := by
    intro A _ _ b i
    have : ∀ l : List (Tri n),
        ∑ c, algebraMap ℚ A ((l.map (Pi.single c 1)).sum) * b c = (l.map b).sum := by
      intro l
      induction l with
      | nil => simp
      | cons d l ih =>
        simp only [List.map_cons, List.sum_cons, map_add, add_mul, Finset.sum_add_distrib, ih]
        congr 1
        rw [Finset.sum_eq_single d]
        · simp
        · intro c _ hc; simp [Pi.single_eq_of_ne hc.symm]
        · simp
    exact this _
  refine ⟨m, K, R, fun A _ _ a ↦ ⟨fun i ↦ ?_, ?_⟩, fun A _ _ b hb ↦ ?_⟩
  · have : mA A E * mA A K = 0 := by
      unfold mA
      rw [← Matrix.map_mul, h1, Matrix.map_zero _ (map_zero _)]
    rw [← key, mulVec_mulVec, this, zero_mulVec]; rfl
  · have : mA A R * mA A K = 1 := by
      unfold mA
      rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [mulVec_mulVec, this, one_mulVec]
  · have : mA A K * mA A R = 1 + mA A Q * mA A E := by
      unfold mA
      rw [← Matrix.map_mul, h3, Matrix.map_add _ (map_add _),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul]
    have z : mA A E *ᵥ b = 0 := funext fun i ↦ (key A b i).trans (hb i)
    rw [mulVec_mulVec, this, add_mulVec, one_mulVec, ← mulVec_mulVec, z, mulVec_zero, add_zero]

theorem map_mA_mulVec {a b A B : Type} [Fintype b] [CommRing A] [Algebra ℚ A] [CommRing B]
    [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (M : Matrix a b ℚ) (v : b → A) (i : a) :
    φ ((mA A M *ᵥ v) i) = (mA B M *ᵥ fun j ↦ φ (v j)) i := by
  simp [mA, mulVec, dotProduct]

/-! ### Collinear triples -/

section
variable {P : Fin n → Fin r → ℚ} {t : Fin n → Fin r} {π : Fin n → Fin n → Fin r × Fin r}
  {b : ∀ i : Fin n, Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) → ℚ}
  {L : Fin n → Fin n → Fin n → ℚ}

theorem coll_swap (S : Setup P t π b L) {i j k} (h : Collinear3 P i j k) : Collinear3 P j i k := by
  rw [← S.rel.supp] at h ⊢
  rwa [S.rel.alt, neg_ne_zero]

theorem coll_rot {i j k} (h : Collinear3 P i j k) : Collinear3 P j k i := by
  refine ⟨h.2.1, h.2.2.1.symm, h.1.symm, fun hl ↦ h.2.2.2 ?_⟩
  have := hl.comp ![2, 0, 1] (by decide)
  convert this using 1
  ext x; fin_cases x <;> rfl

/-- A property of three points with distinct labels may be checked on increasing labels. -/
theorem of_sorted {Q : Ix n → Ix n → Ix n → Prop} (rot : ∀ u v t, Q u v t → Q v t u)
    (swap : ∀ u v t, Q u v t → Q v u t) (h : ∀ u v t, u.1 < v.1 → v.1 < t.1 → Q u v t)
    (u v t : Ix n) (d : Distinct u v t) : Q u v t := by
  obtain ⟨d1, d2, d3⟩ := d
  rcases lt_or_gt_of_ne d1 with a | a <;> rcases lt_or_gt_of_ne d2 with c | c <;>
    rcases lt_or_gt_of_ne d3 with e | e
  · exact h _ _ _ a c
  · exact h _ _ _ a c
  · exact swap _ _ _ (rot _ _ _ (rot _ _ _ (h u t v e c)))
  · exact rot _ _ _ (h t u v e a)
  · exact swap _ _ _ (h v u t a e)
  · exact rot _ _ _ (rot _ _ _ (h v t u c e))
  · exact swap _ _ _ (rot _ _ _ (h t v u c a))
  · exact swap _ _ _ (rot _ _ _ (h t v u c a))

/-- The collinear triples with increasing labels, which carry the free numbers. -/
abbrev Tr (P : Fin n → Fin r → ℚ) :=
  {c : Tri n // c.1.1 < c.2.1.1 ∧ c.2.1.1 < c.2.2.1 ∧ Collinear3 P c.1.1 c.2.1.1 c.2.2.1}

noncomputable instance (P : Fin n → Fin r → ℚ) : Fintype (Tr P) := by
  classical exact Subtype.fintype _

section
variable (π) {A B : Type} [CommRing A] [CommRing B] (p : Fin n → Fin r → A) (x : Tr P → A)

/-- The coefficients in `p k = s₁ p i + s₂ p j`. -/
noncomputable def s1 (i j k : Fin n) : A := mn p (π i j) k j * Ring.inverse (mn p (π i j) i j)
noncomputable def s2 (i j k : Fin n) : A := mn p (π i j) i k * Ring.inverse (mn p (π i j) i j)

open Classical in
noncomputable def xat (u v t : Ix n) : A :=
  if h : u.1 < v.1 ∧ v.1 < t.1 ∧ Collinear3 P u.1 v.1 t.1 then x ⟨(u, v, t), h⟩ else 0

/-- The part on distinct labels, for increasing first two labels. -/
noncomputable def D1 (u v t : Ix n) : A :=
  if v.1 < t.1 then xat x u v t
  else if t.1 < u.1 then -(s1 π p t.1 u.1 v.1) * xat x t u v
  else s2 π p u.1 t.1 v.1 * xat x u t v

noncomputable def Dp (u v t : Ix n) : A :=
  if u.1 < v.1 then D1 π p x u v t else if v.1 < u.1 then -D1 π p x v u t else 0

theorem Dp_self (u t : Ix n) : Dp π p x u u t = 0 := by simp [Dp]

theorem Dp_alt (u v t : Ix n) : Dp π p x u v t + Dp π p x v u t = 0 := by
  unfold Dp
  rcases lt_trichotomy u.1 v.1 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem xat_zero {u v t : Ix n} (h : ¬(u.1 < v.1 ∧ v.1 < t.1)) : xat x u v t = 0 :=
  dite_eq_right fun e ↦ h ⟨e.1, e.2.1⟩

theorem Dp_nondistinct {u v t : Ix n} (h : ¬Distinct u v t) : Dp π p x u v t = 0 := by
  have D : ∀ u v : Ix n, u.1 < v.1 → t.1 = u.1 ∨ t.1 = v.1 → D1 π p x u v t = 0 := by
    intro u v huv ht
    unfold D1
    rcases ht with ht | ht
    · rw [ite_eq_right (by rw [ht]; exact huv.not_gt), ite_eq_right (by rw [ht]; exact lt_irrefl _),
        xat_zero x (by rw [ht]; simp), mul_zero]
    · rw [ite_eq_right (by rw [ht]; exact lt_irrefl _), ite_eq_right (by rw [ht]; exact huv.not_gt),
        xat_zero x (by rw [ht]; simp), mul_zero]
  unfold Distinct at h
  unfold Dp
  split_ifs with h1 h2
  · refine D u v h1 ?_
    by_contra hc
    rw [not_or] at hc
    exact h ⟨h1.ne, Ne.symm hc.2, Ne.symm hc.1⟩
  · rw [D v u h2, neg_zero]
    by_contra hc
    rw [not_or] at hc
    exact h ⟨h2.ne', Ne.symm hc.1, Ne.symm hc.2⟩
  · rfl

theorem Dp_sorted {u v t : Ix n} (h1 : u.1 < v.1) (h2 : v.1 < t.1) :
    Dp π p x u v t = xat x u v t ∧
    Dp π p x v t u = -(s1 π p u.1 v.1 t.1) * xat x u v t ∧
    Dp π p x t u v = -(s2 π p u.1 v.1 t.1 * xat x u v t) := by
  have h3 := h1.trans h2
  refine ⟨?_, ?_, ?_⟩
  · simp [Dp, D1, h1, h2]
  · simp [Dp, D1, h2, h1, h3.not_gt]
  · simp [Dp, D1, h1.not_gt, h2.not_gt, h3, h3.not_gt]

theorem map_xat (φ : A →+* B) (u v t : Ix n) : φ (xat x u v t) = xat (fun c ↦ φ (x c)) u v t := by
  unfold xat; split_ifs <;> simp

theorem map_Dp (φ : A →+* B) (hm : ∀ i j, i ≠ j → IsUnit (mn p (π i j) i j)) (u v t : Ix n) :
    φ (Dp π p x u v t) = Dp π (fun i ν ↦ φ (p i ν)) (fun c ↦ φ (x c)) u v t := by
  have D : ∀ u v : Ix n, u.1 < v.1 → φ (D1 π p x u v t) =
      D1 π (fun i ν ↦ φ (p i ν)) (fun c ↦ φ (x c)) u v t := by
    intro u v huv
    unfold D1
    split_ifs with h1 h2
    · rw [map_xat]
    · rw [map_mul, map_neg, map_xat, s1, s1, map_mul, map_mn, map_ringInverse φ (hm _ _ h2.ne),
        map_mn]
    · by_cases h3 : u.1 < t.1
      · rw [map_mul, map_xat, s2, s2, map_mul, map_mn, map_ringInverse φ (hm _ _ h3.ne), map_mn]
      · rw [xat_zero x fun e ↦ h3 e.1, xat_zero _ fun e ↦ h3 e.1, mul_zero, mul_zero, map_zero]
  unfold Dp
  split_ifs with h1 h2
  · exact D u v h1
  · rw [map_neg, D v u h2]
  · exact map_zero φ
end

/-! ### The equations without frames -/

section
variable {A : Type} [CommRing A]

/-- The Jacobi identity when the second bracket is `p i ⊗ 1`. -/
def jac (p : Fin n → Fin r → A) (β : Ix n → Ix n → Ix n → A) (u v w : Ix n) (ν : Fin r) : A :=
  β v w u * p u.1 ν + β w u v * p v.1 ν + β u v w * p w.1 ν

structure Good (p : Fin n → Fin r → A) (β : Ix n → Ix n → Ix n → A) : Prop where
  diag : ∀ u w, β u u w = 0
  alt : ∀ u v w, β u v w + β v u w = 0
  jac : ∀ u v w ν, jac p β u v w ν = 0

theorem jac_rot (p : Fin n → Fin r → A) (β : Ix n → Ix n → Ix n → A) (u v w ν) :
    jac p β v w u ν = jac p β u v w ν := by unfold Res.jac; ring

theorem jac_swap {p : Fin n → Fin r → A} {β : Ix n → Ix n → Ix n → A}
    (h : ∀ u v w, β u v w + β v u w = 0) (u v w ν) : jac p β v u w ν = -jac p β u v w ν := by
  unfold Res.jac
  linear_combination p u.1 ν * h w v u + p v.1 ν * h u w v + p w.1 ν * h v u w

/-- The units and relations the points have near the mark. -/
structure Units (P : Fin n → Fin r → ℚ) (π : Fin n → Fin n → Fin r × Fin r)
    (rows : Tri n → Fin 3 → Fin r) (p : Fin n → Fin r → A) : Prop where
  two : ∀ i j, i ≠ j → IsUnit (mn p (π i j) i j)
  three : ∀ u v w : Ix n, u.1 < v.1 → v.1 < w.1 → ¬Collinear3 P u.1 v.1 w.1 →
    IsUnit (mn3 p u.1 v.1 w.1 (rows (u, v, w)))

/-- In a collinear triple the third point is a combination of the first two. -/
theorem rel_of_minors {p : Fin n → Fin r → A} {i j k : Fin n}
    (hm : IsUnit (mn p (π i j) i j)) (h : ∀ ν, mn3 p i j k ν = 0) (ν) :
    p k ν = s1 π p i j k * p i ν + s2 π p i j k * p j ν := by
  have := h ![(π i j).1, (π i j).2, ν]
  rw [mn3, det_fin_three] at this
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val] at this
  unfold s1 s2
  have e := Ring.mul_inverse_cancel _ hm
  generalize Ring.inverse (mn p (π i j) i j) = d at e ⊢
  unfold mn at e ⊢
  linear_combination d * this - p k ν * e

variable [Algebra ℚ A] {m : ℕ} {K : Matrix (Tri n) (Fin m) ℚ} {R : Matrix (Fin m) (Tri n) ℚ}
  {p : Fin n → Fin r → A} {rows : Tri n → Fin 3 → Fin r}

/-- The first bracket without frames, from the free numbers. -/
noncomputable def beta (π : Fin n → Fin n → Fin r × Fin r) (K : Matrix (Tri n) (Fin m) ℚ) (p : Fin n → Fin r → A)
    (a : Fin m → A) (x : Tr P → A) (u v w : Ix n) : A :=
  (mA A K *ᵥ a) (u, v, w) + Dp π p x u v w

omit [Algebra ℚ A] in
theorem lin_distinct {b : Tri n → A} (h : Lin b) {u v w : Ix n} (d : Distinct u v w) :
    b (u, v, w) = 0 := by
  simpa [terms, d] using h ((u, v, w), 1)

theorem good_beta (Sp : Split n m K R) (hp : Units P π rows p)
    (hc : ∀ i j k, Collinear3 P i j k → ∀ ν, mn3 p i j k ν = 0) (a : Fin m → A) (x : Tr P → A) :
    Good p (beta π K p a x) := by
  have lin := (Sp.sol A a).1
  set c := mA A K *ᵥ a with hcdef
  have diag : ∀ u w, beta π K p a x u u w = 0 := by
    intro u w
    have : c (u, u, w) = 0 := by simpa [terms] using lin ((u, u, w), 0)
    rw [beta, ← hcdef, this, Dp_self, add_zero]
  have alt : ∀ u v w, beta π K p a x u v w + beta π K p a x v u w = 0 := by
    intro u v w
    by_cases huv : u = v
    · subst huv; rw [diag, add_zero]
    have : c (u, v, w) + c (v, u, w) = 0 := by simpa [terms, huv] using lin ((u, v, w), 0)
    unfold beta
    rw [← hcdef]
    linear_combination this + Dp_alt π p x u v w
  refine ⟨diag, alt, fun u v w ν ↦ ?_⟩
  by_cases d : Distinct u v w
  · revert d
    refine of_sorted (Q := fun u v w ↦ Res.jac p (beta π K p a x) u v w ν = 0)
      (fun u v w h ↦ (jac_rot ..).trans h)
      (fun u v w h ↦ by rw [jac_swap alt, h, neg_zero]) (fun u v w h1 h2 ↦ ?_) u v w
    have h3 := h1.trans h2
    have e1 : c (u, v, w) = 0 := lin_distinct lin ⟨h1.ne, h2.ne, h3.ne⟩
    have e2 : c (v, w, u) = 0 := lin_distinct lin ⟨h2.ne, h3.ne', h1.ne'⟩
    have e3 : c (w, u, v) = 0 := lin_distinct lin ⟨h3.ne', h1.ne, h2.ne'⟩
    obtain ⟨d1, d2, d3⟩ := Dp_sorted π p x h1 h2
    unfold Res.jac beta
    rw [← hcdef, e1, e2, e3, d1, d2, d3]
    by_cases col : Collinear3 P u.1 v.1 w.1
    · have := rel_of_minors (hp.two _ _ h1.ne) (hc _ _ _ col) ν
      linear_combination xat x u v w * this
    · have : xat x u v w = 0 := dite_eq_right fun e ↦ col e.2.2
      rw [this]; ring
  · have nd : ∀ u v w : Ix n, ¬Distinct u v w → u.1 = v.1 →
        Res.jac p (beta π K p a x) u v w ν = 0 := by
      intro u v w d huv
      have d2 : ¬Distinct v w u := fun e ↦ d ⟨e.2.2.symm, e.1, e.2.1.symm⟩
      have d3 : ¬Distinct w u v := fun e ↦ d ⟨e.2.1, e.2.2.symm, e.1.symm⟩
      unfold Res.jac beta
      rw [← hcdef, Dp_nondistinct π p x d, Dp_nondistinct π p x d2, Dp_nondistinct π p x d3,
        ← huv]
      simp only [add_zero]
      by_cases hw : w.1 = u.1
      · have : c (v, w, u) + (c (w, u, v) + c (u, v, w)) = 0 := by
          simpa [terms, d, huv, hw] using lin ((u, v, w), 1)
        rw [hw]
        linear_combination p u.1 ν * this
      · have h1 : c (u, v, w) = 0 := by
          simpa [terms, d, ← huv, hw] using lin ((u, v, w), 1)
        have h2 : c (v, w, u) + c (w, u, v) = 0 := by
          simpa [terms, ← huv, hw] using lin ((u, v, w), 2)
        rw [h1]
        linear_combination p u.1 ν * h2
    by_cases h1 : u.1 = v.1
    · exact nd u v w d h1
    by_cases h2 : v.1 = w.1
    · rw [← jac_rot]
      exact nd v w u (fun e ↦ d ⟨e.2.2.symm, e.1, e.2.1.symm⟩) h2
    have h3 : w.1 = u.1 := by
      by_contra h3
      exact d ⟨h1, h2, Ne.symm h3⟩
    rw [← jac_rot, ← jac_rot]
    exact nd w u v (fun e ↦ d ⟨e.2.1, e.2.2.symm, e.1.symm⟩) h3

/-- The part of a bracket on triples without three distinct labels. -/
def low (β : Ix n → Ix n → Ix n → A) (c : Tri n) : A :=
  if Distinct c.1 c.2.1 c.2.2 then 0 else β c.1 c.2.1 c.2.2

variable {β : Ix n → Ix n → Ix n → A}

omit [Algebra ℚ A] in
theorem lin_low (hG : Good p β) (hp1 : ∀ i, p i (t i) = 1) (hp : Units P π rows p) :
    Lin (low β) := by
  rintro ⟨⟨u, v, w⟩, k⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · by_cases huv : u = v
    · have : ¬Distinct u u w := fun e ↦ e.1 rfl
      simp [terms, huv, low, hG.diag]
    · have e : Distinct v u w ↔ Distinct u v w := by
        unfold Distinct
        exact ⟨fun h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩, fun h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      simp only [terms, ite_true, ite_eq_right huv, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, low, e]
      split_ifs
      · rw [add_zero]
      · exact hG.alt u v w
  · by_cases d : Distinct u v w
    · simp [terms, d, low]
    by_cases huv : u.1 = v.1
    swap
    · simp [terms, d, huv]
    have d2 : ¬Distinct v w u := fun e ↦ d ⟨e.2.2.symm, e.1, e.2.1.symm⟩
    have d3 : ¬Distinct w u v := fun e ↦ d ⟨e.2.1, e.2.2.symm, e.1.symm⟩
    by_cases hw : w.1 = u.1
    · have := hG.jac u v w (t u.1)
      rw [Res.jac, ← huv, hw, hp1] at this
      simp only [mul_one] at this
      simpa [terms, d, huv, hw, low, d2, d3, add_assoc] using this
    · have := (two_zero (hp.two _ _ (Ne.symm hw)) (a := β v w u + β w u v) (b := β u v w)
        fun ν ↦ by
          have := hG.jac u v w ν
          rw [Res.jac, ← huv] at this
          linear_combination this).2
      simpa [terms, d, ← huv, hw, low] using this
  · by_cases h : u.1 = v.1 ∧ w.1 ≠ u.1
    swap
    · simp [terms, h]
    obtain ⟨huv, hw⟩ := h
    have d2 : ¬Distinct v w u := fun e ↦ e.2.2 huv.symm
    have d3 : ¬Distinct w u v := fun e ↦ e.2.1 huv
    have := (two_zero (hp.two _ _ (Ne.symm hw)) (a := β v w u + β w u v) (b := β u v w)
      fun ν ↦ by
        have := hG.jac u v w ν
        rw [Res.jac, ← huv] at this
        linear_combination this).1
    simpa [terms, ← huv, hw, low, d2, d3] using this

omit [Algebra ℚ A] in
/-- On distinct labels a solution is determined by its values at increasing collinear
triples. -/
theorem dist_eq (hG : Good p β) (hp : Units P π rows p)
    (hc : ∀ i j k, Collinear3 P i j k → ∀ ν, mn3 p i j k ν = 0) (u v w : Ix n)
    (d : Distinct u v w) :
    β u v w = Dp π p (fun c : Tr P ↦ β c.1.1 c.1.2.1 c.1.2.2) u v w ∧
    β v w u = Dp π p (fun c : Tr P ↦ β c.1.1 c.1.2.1 c.1.2.2) v w u ∧
    β w u v = Dp π p (fun c : Tr P ↦ β c.1.1 c.1.2.1 c.1.2.2) w u v := by
  set x := fun c : Tr P ↦ β c.1.1 c.1.2.1 c.1.2.2 with hxdef
  revert d
  refine of_sorted (Q := fun u v w ↦ β u v w = Dp π p x u v w ∧ β v w u = Dp π p x v w u ∧
      β w u v = Dp π p x w u v) (fun u v w h ↦ ⟨h.2.1, h.2.2, h.1⟩) (fun u v w h ↦ ?_)
    (fun u v w h1 h2 ↦ ?_) u v w
  · obtain ⟨a, b', c⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hG.alt v u w - Dp_alt π p x v u w - a
    · linear_combination hG.alt u w v - Dp_alt π p x u w v - c
    · linear_combination hG.alt w v u - Dp_alt π p x w v u - b'
  obtain ⟨d1, d2, d3⟩ := Dp_sorted π p x h1 h2
  rw [d1, d2, d3]
  have J := hG.jac u v w
  simp only [Res.jac] at J
  by_cases col : Collinear3 P u.1 v.1 w.1
  · have e : xat x u v w = β u v w := dite_eq_left ⟨h1, h2, col⟩
    rw [e]
    have := two_zero (hp.two _ _ h1.ne) (a := β v w u + s1 π p u.1 v.1 w.1 * β u v w)
      (b := β w u v + s2 π p u.1 v.1 w.1 * β u v w) fun ν ↦ by
        have r := rel_of_minors (hp.two _ _ h1.ne) (hc _ _ _ col) ν
        linear_combination J ν - β u v w * r
    exact ⟨rfl, by linear_combination this.1, by linear_combination this.2⟩
  · have e : xat x u v w = 0 := dite_eq_right fun e ↦ col e.2.2
    have z := det_mul_rel (Matrix.of fun i y : Fin 3 ↦ p (![u.1, v.1, w.1] i) (rows (u, v, w) y))
      ![β v w u, β w u v, β u v w] fun y ↦ by
        simpa [Fin.sum_univ_three] using J (rows (u, v, w) y)
    have z' := fun i ↦ (hp.three u v w h1 h2 col).mul_right_eq_zero.mp (z i)
    have a : β v w u = 0 := z' 0
    have b' : β w u v = 0 := z' 1
    have c : β u v w = 0 := z' 2
    rw [e, a, b', c]
    simp

omit [Algebra ℚ A] in
/-- A unit value at an increasing collinear triple forces its minors to vanish, in every order. -/
theorem minors_zero (S : Setup P t π b L) (hG : Good p β)
    (hx : ∀ c : Tr P,
      IsUnit (β (⟨c.1.1.1, ⟨0, by omega⟩⟩) ⟨c.1.2.1.1, ⟨0, by omega⟩⟩ ⟨c.1.2.2.1, ⟨0, by omega⟩⟩))
    (i j k : Fin n) (col : Collinear3 P i j k) (ν : Fin 3 → Fin r) : mn3 p i j k ν = 0 := by
  let z : ∀ i : Fin n, Ix n := fun i ↦ ⟨i, ⟨0, by omega⟩⟩
  have key : ∀ u v w : Ix n, Distinct u v w → u = z u.1 → v = z v.1 → w = z w.1 →
      Collinear3 P u.1 v.1 w.1 → ∃ a b' c : A,
        (∀ ν, a * p u.1 ν + b' * p v.1 ν + c * p w.1 ν = 0) ∧
        (IsUnit a ∨ IsUnit b' ∨ IsUnit c) := by
    refine of_sorted (fun u v w h hv hw hu col ↦ ?_) (fun u v w h hv hu hw col ↦ ?_)
      (fun u v w h1 h2 hu hv hw col ↦ ?_)
    · obtain ⟨a, b', c, e, un⟩ := h hu hv hw (coll_rot (coll_rot col))
      refine ⟨b', c, a, fun ν ↦ by linear_combination e ν, ?_⟩
      rcases un with h | h | h
      exacts [.inr (.inr h), .inl h, .inr (.inl h)]
    · obtain ⟨a, b', c, e, un⟩ := h hu hv hw (coll_swap S col)
      refine ⟨b', a, c, fun ν ↦ by linear_combination e ν, ?_⟩
      rcases un with h | h | h
      exacts [.inr (.inl h), .inl h, .inr (.inr h)]
    · refine ⟨β v w u, β w u v, β u v w, hG.jac u v w, .inr (.inr ?_)⟩
      have := hx ⟨(u, v, w), h1, h2, col⟩
      rwa [show (⟨u.1, _⟩ : Ix n) = u from hu.symm, show (⟨v.1, _⟩ : Ix n) = v from hv.symm,
        show (⟨w.1, _⟩ : Ix n) = w from hw.symm] at this
  obtain ⟨a, b', c, e, un⟩ :=
    key (z i) (z j) (z k) ⟨col.1, col.2.1, col.2.2.1⟩ rfl rfl rfl col
  have h := det_mul_rel (Matrix.of fun x y : Fin 3 ↦ p (![i, j, k] x) (ν y)) ![a, b', c]
    fun y ↦ by simpa [Fin.sum_univ_three] using e (ν y)
  rcases un with u | u | u
  · exact u.mul_left_eq_zero.mp (h 0)
  · exact u.mul_left_eq_zero.mp (h 1)
  · exact u.mul_left_eq_zero.mp (h 2)

/-- Every solution is `beta` of its own free numbers. -/
theorem beta_eq (Sp : Split n m K R) (hG : Good p β) (hp1 : ∀ i, p i (t i) = 1)
    (hp : Units P π rows p)
    (hc : ∀ i j k, Collinear3 P i j k → ∀ ν, mn3 p i j k ν = 0) :
    beta π K p (mA A R *ᵥ low β) (fun c : Tr P ↦ β c.1.1 c.1.2.1 c.1.2.2) = β := by
  funext u v w
  rw [beta, Sp.span A _ (lin_low hG hp1 hp), low]
  split_ifs with d
  · rw [zero_add, ← (dist_eq hG hp hc u v w d).1]
  · rw [Dp_nondistinct _ _ _ d, add_zero]

/-- The free numbers of `beta` are the ones it was built from. -/
theorem free_beta (Sp : Split n m K R) (a : Fin m → A) (x : Tr P → A) :
    mA A R *ᵥ low (beta π K p a x) = a ∧
    (fun c : Tr P ↦ beta π K p a x c.1.1 c.1.2.1 c.1.2.2) = x := by
  obtain ⟨lin, ra⟩ := Sp.sol A a
  constructor
  · have : low (beta π K p a x) = mA A K *ᵥ a := by
      funext ⟨u, v, w⟩
      unfold low beta
      split_ifs with d
      · exact (lin_distinct lin d).symm
      · rw [Dp_nondistinct _ _ _ d, add_zero]
    rw [this, ra]
  · funext c
    obtain ⟨⟨u, v, w⟩, h1, h2, col⟩ := c
    rw [beta, lin_distinct lin (u := u) (v := v) (w := w) ⟨h1.ne, h2.ne, (h1.trans h2).ne⟩,
      zero_add, (Dp_sorted π p x h1 h2).1]
    exact dite_eq_left ⟨h1, h2, col⟩

end

/-! ### The frames -/

section
variable {V A : Type} [Fintype V] [CommRing A]

theorem tr_tr (g g' k k' : Matrix V V A) (B : V → V → V → A) :
    tr g k (tr g' k' B) = tr (g * g') (k * k') B := by
  have sw : ∀ f : V → V → V → V → V → V → A,
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ h, f a b c d e h =
        ∑ d, ∑ e, ∑ h, ∑ a, ∑ b, ∑ c, f a b c d e h := by
    intro f
    have := Finset.sum_comm (s := (Finset.univ : Finset (V × V × V)))
      (t := (Finset.univ : Finset (V × V × V)))
      (f := fun x y ↦ f x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2)
    simpa only [Fintype.sum_prod_type] using this
  have three : ∀ (f g h : V → A) (d : A), (∑ u, f u) * (∑ v, g v) * (∑ w, h w) * d =
      ∑ u, ∑ v, ∑ w, f u * g v * h w * d := by
    intro f g h d
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  funext a b c
  simp only [tr, Matrix.mul_apply, three]
  simp only [Finset.mul_sum]
  rw [sw]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tr_one [DecidableEq V] (B : V → V → V → A) : tr 1 1 B = B := by
  funext a b c
  simp [tr, Matrix.one_apply]

theorem tr_smul (d : A) (g k : Matrix V V A) (B : V → V → V → A) (a b c) :
    tr (d • g) k B a b c = d ^ 2 * tr g k B a b c := by
  simp only [tr, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun w _ ↦ by ring

theorem map_tr {A' : Type} [CommRing A'] (φ : A →+* A') (g k : Matrix V V A)
    (B : V → V → V → A) (a b c) :
    φ (tr g k B a b c) = tr (g.map φ) (k.map φ) (fun a b c ↦ φ (B a b c)) a b c := by
  simp [tr]
end

section
variable {A : Type} [CommRing A] [Algebra ℚ A] (y : Par t π → A)

/-- The first bracket of a parameter with the frames removed. -/
noncomputable def unframe : Ix n → Ix n → Ix n → A :=
  tr (parG t π y)⁻¹ (parK t π y) (parB t π y)

omit [Algebra ℚ A] in
theorem unframe_back (hg : IsUnit (parG t π y).det) (hk : IsUnit (parK t π y).det) :
    tr (parG t π y) (parK t π y)⁻¹ (unframe y) = parB t π y := by
  rw [unframe, tr_tr, mul_nonsing_inv _ hg, nonsing_inv_mul _ hk, tr_one]

/-- With `z = 0` the pulled back system is the system without frames. -/
theorem sol_iff (hz : ∀ q, y (.inr (.inr (.inr (.inr q)))) = 0) (hg : IsUnit (parG t π y).det)
    (hk : IsUnit (parK t π y).det) :
    Sol (pull (frame t π) (lawEqs ℚ (Ix n) (Ix n) (Fin r))) A y ↔
      Good (parP t π y) (unframe y) := by
  let S : Fin r → Matrix (Ix n) (Ix n) A := fun ν ↦ Matrix.diagonal fun v ↦ parP t π y v.1 ν
  have hC : ∀ ν, frameC t π y ν = parG t π y * S ν * parK t π y := by
    intro ν
    have Z : parZ t π y ν = 0 := by ext v w; simp [parZ, hz]
    rw [frameC, sliceC, Z, add_zero]
  have hS : ∀ (β : Ix n → Ix n → Ix n → A) (u v w ν),
      cyc β (fun u w ν ↦ S ν u w) u v w ν = Res.jac (parP t π y) β u v w ν := by
    intro β u v w ν
    simp [cyc_eq, jterm, S, Res.jac, Matrix.diagonal_apply]
  rw [sol_pull_iff, sol_law_iff]
  simp only [aeval_frame_inl, aeval_frame_inr, hC]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun u w ↦ tr_self h1 h2 _ _, fun u v w ↦ tr_alt h2 _ _ _, fun u v w ν ↦ ?_⟩
    have := cyc_frame (d := 1) (g := parG t π y) (g' := (parG t π y)⁻¹) (k := parK t π y)
      (by rw [nonsing_inv_mul _ hg, one_smul]) S (parB t π y) u v w ν
    rw [one_mul, hS] at this
    rw [unframe, ← this]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ ?_
    exact mul_eq_zero_of_right _ (h3 a b c ν)
  · intro h
    have back := unframe_back y hg hk
    refine ⟨fun u w ↦ ?_, fun u v w ↦ ?_, fun u v w ν ↦ ?_⟩
    · rw [← back]; exact tr_self h.diag h.alt _ _
    · rw [← back]; exact tr_alt h.alt _ _ _
    · have e : (fun u w ν ↦ ((parG t π y)⁻¹ * (parG t π y * S ν * parK t π y) *
          (parK t π y)⁻¹) u w) = fun u w ν ↦ S ν u w := by
        funext u w ν
        rw [Matrix.mul_assoc (parG t π y), nonsing_inv_mul_cancel_left _ _ hg,
          mul_nonsing_inv_cancel_right _ _ hk]
      have := cyc_frame (d := 1) (g := (parG t π y)⁻¹) (g' := parG t π y) (k := (parK t π y)⁻¹)
        (by rw [mul_nonsing_inv _ hg, one_smul])
        (fun ν ↦ parG t π y * S ν * parK t π y) (unframe y) u v w ν
      rw [one_mul, back, e] at this
      change cyc (parB t π y) (fun u w ν ↦ (parG t π y * S ν * parK t π y) u w) u v w ν = 0
      rw [← this]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hS, h.jac, mul_zero]
end

/-! ### The two maps -/

/-- The free coordinates: both frames, the solutions of the linear system, and the numbers. -/
abbrev Rho (P : Fin n → Fin r → ℚ) (m : ℕ) :=
  (Ix n × Ix n) ⊕ {q : Ix n × Ix n // q.1.1 ≠ q.2.1} ⊕ Fin m ⊕ Tr P

section
variable {m : ℕ} {A B : Type} [CommRing A] [CommRing B] (x : (Fin n × Fin r) ⊕ Rho P m → A)

def pX (i : Fin n) (ν : Fin r) : A := x (.inl (i, ν))
def gX : Matrix (Ix n) (Ix n) A := Matrix.of fun v w ↦ x (.inr (.inl (v, w)))
def kX : Matrix (Ix n) (Ix n) A := Matrix.of fun v w ↦
  if h : v.1 ≠ w.1 then x (.inr (.inr (.inl ⟨(v, w), h⟩))) else if v = w then 1 else 0
def aX (j : Fin m) : A := x (.inr (.inr (.inr (.inl j))))
def cX (c : Tr P) : A := x (.inr (.inr (.inr (.inr c))))

theorem map_kX (φ : A →+* B) : (kX x).map φ = kX (φ ∘ x) := by
  ext v w; simp only [kX, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

variable [Algebra ℚ A] (K : Matrix (Tri n) (Fin m) ℚ) (π)

noncomputable def betaX : Ix n → Ix n → Ix n → A := beta π K (pX x) (aX x) (cX x)

noncomputable def F : Par t π → A :=
  Sum.elim (fun q ↦ tr (gX x) (kX x)⁻¹ (betaX π x K) q.1 q.2.1 q.2.2) <|
  Sum.elim (fun q ↦ pX x q.1.1 q.1.2) <|
  Sum.elim (fun q ↦ gX x q.1 q.2) <|
  Sum.elim (fun q ↦ kX x q.1.1 q.1.2) fun _ ↦ 0

theorem parG_F : parG t π (F π x K) = gX x := rfl
theorem parK_F : parK t π (F π x K) = kX x := by
  ext v w
  by_cases h : v.1 ≠ w.1
  · simp only [parK, Matrix.of_apply, dite_eq_left h]; rfl
  · simp only [parK, kX, Matrix.of_apply, dite_eq_right h]
theorem parP_F (h : ∀ i, pX x i (t i) = 1) : parP t π (F π x K) = pX x := by
  funext i ν
  unfold parP
  split_ifs with e
  · rfl
  · rw [not_not.mp e, h]

variable {π}

noncomputable def G (R : Matrix (Fin m) (Tri n) ℚ) (y : Par t π → A) :
    (Fin n × Fin r) ⊕ Rho P m → A :=
  Sum.elim (fun q ↦ parP t π y q.1 q.2) <|
  Sum.elim (fun q ↦ parG t π y q.1 q.2) <|
  Sum.elim (fun q ↦ parK t π y q.1.1 q.1.2) <|
  Sum.elim (mA A R *ᵥ low (unframe y)) fun c ↦ unframe y c.1.1 c.1.2.1 c.1.2.2

variable (R : Matrix (Fin m) (Tri n) ℚ) (y : Par t π → A)

theorem kX_G : kX (G (P := P) R y) = parK t π y := by
  ext v w
  by_cases h : v.1 ≠ w.1
  · simp only [kX, Matrix.of_apply, dite_eq_left h]; rfl
  · simp only [parK, kX, Matrix.of_apply, dite_eq_right h]

variable [Algebra ℚ B] {K}

theorem map_F (φ : A →ₐ[ℚ] B) (hk : IsUnit (kX x).det)
    (hm : ∀ i j, i ≠ j → IsUnit (mn (pX x) (π i j) i j)) :
    F π (t := t) (φ ∘ x) K = φ ∘ F π x K := by
  have e : ∀ u v w, φ (betaX π x K u v w) = betaX π (φ ∘ x) K u v w := by
    intro u v w
    unfold betaX beta
    rw [map_add, map_mA_mulVec]
    exact congrArg _ (map_Dp π (pX x) (cX x) φ.toRingHom hm u v w)
  have ek : (kX x)⁻¹.map φ.toRingHom = (kX (φ ∘ x))⁻¹ :=
    (map_inv _ _ hk).trans (congrArg _ (map_kX x φ.toRingHom))
  have eb : (fun a b c ↦ φ.toRingHom (betaX π x K a b c)) = betaX π (φ ∘ x) K := by
    funext a b c; exact e a b c
  funext q
  rcases q with ⟨u, v, w⟩ | q | q | q | q
  · change _ = φ.toRingHom (tr (gX x) (kX x)⁻¹ (betaX π x K) u v w)
    rw [map_tr, ek, eb]; rfl
  · rfl
  · rfl
  · change kX (φ ∘ x) q.1.1 q.1.2 = φ.toRingHom (kX x q.1.1 q.1.2)
    exact (congrFun (congrFun (map_kX x φ.toRingHom) q.1.1) q.1.2).symm
  · exact (map_zero φ).symm

theorem map_G (φ : A →ₐ[ℚ] B) (hg : IsUnit (parG t π y).det) :
    G (P := P) R (φ ∘ y) = φ ∘ G R y := by
  have eP : ∀ i ν, φ (parP t π y i ν) = parP t π (φ ∘ y) i ν :=
    fun i ν ↦ map_parP φ.toRingHom y i ν
  have eG : (parG t π y).map φ.toRingHom = parG t π (φ ∘ y) := map_parG φ.toRingHom y
  have eK : (parK t π y).map φ.toRingHom = parK t π (φ ∘ y) := map_parK φ.toRingHom y
  have eI : (parG t π y)⁻¹.map φ.toRingHom = (parG t π (φ ∘ y))⁻¹ :=
    (map_inv _ _ hg).trans (congrArg _ eG)
  have eU : ∀ u v w, φ (unframe y u v w) = unframe (φ ∘ y) u v w := by
    intro u v w
    change φ.toRingHom (tr _ _ _ u v w) = _
    rw [map_tr, eI, eK]; rfl
  funext q
  rcases q with q | q | q | q | c
  · exact (eP _ _).symm
  · rfl
  · change parK t π (φ ∘ y) q.1.1 q.1.2 = φ (parK t π y q.1.1 q.1.2)
    rw [← eK]; rfl
  · change (mA B R *ᵥ low (unframe (φ ∘ y))) q = φ ((mA A R *ᵥ low (unframe y)) q)
    rw [map_mA_mulVec]
    congr 2
    funext c
    unfold low
    split_ifs
    · exact (map_zero φ).symm
    · exact (eU _ _ _).symm
  · exact (eU _ _ _).symm
end

/-! ### The open sets -/

section
variable {A B : Type} [CommRing A] [CommRing B]

variable (π) in
/-- The product of the minors of all pairs of points. -/
def pairs (p : Fin n → Fin r → A) : A :=
  ∏ i, ∏ j, if i ≠ j then mn p (π i j) i j else 1

theorem isUnit_pairs {p : Fin n → Fin r → A} :
    IsUnit (pairs π p) ↔ ∀ i j, i ≠ j → IsUnit (mn p (π i j) i j) := by
  unfold pairs
  simp only [IsUnit.prod_univ_iff]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  split_ifs with h
  · simp [h]
  · simp [h]

theorem map_pairs (φ : A →+* B) (p : Fin n → Fin r → A) :
    φ (pairs π p) = pairs π (fun i ν ↦ φ (p i ν)) := by
  unfold pairs
  simp only [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [map_mn]

open Classical in
variable (P) in
/-- The product of the chosen minors of the noncollinear triples. -/
noncomputable def triples (rows : Tri n → Fin 3 → Fin r) (p : Fin n → Fin r → A) : A :=
  ∏ c : Tri n, if c.1.1 < c.2.1.1 ∧ c.2.1.1 < c.2.2.1 ∧ ¬Collinear3 P c.1.1 c.2.1.1 c.2.2.1
    then mn3 p c.1.1 c.2.1.1 c.2.2.1 (rows c) else 1

theorem isUnit_triples {rows : Tri n → Fin 3 → Fin r} {p : Fin n → Fin r → A}
    (h : IsUnit (triples P rows p)) (u v w : Ix n) (h1 : u.1 < v.1) (h2 : v.1 < w.1)
    (col : ¬Collinear3 P u.1 v.1 w.1) : IsUnit (mn3 p u.1 v.1 w.1 (rows (u, v, w))) := by
  have := IsUnit.prod_univ_iff.mp h (u, v, w)
  rwa [ite_eq_left ⟨h1, h2, col⟩] at this

theorem map_triples (φ : A →+* B) (rows : Tri n → Fin 3 → Fin r) (p : Fin n → Fin r → A) :
    φ (triples P rows p) = triples P rows (fun i ν ↦ φ (p i ν)) := by
  unfold triples
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp [map_mn3]

/-- The triple of first basis vectors of three labels. -/
def zt (c : Tri n) : Tri n :=
  (⟨c.1.1, ⟨0, by omega⟩⟩, ⟨c.2.1.1, ⟨0, by omega⟩⟩, ⟨c.2.2.1, ⟨0, by omega⟩⟩)

variable (P) in
/-- The product of the free numbers at first basis vectors, computed with the adjugate. -/
noncomputable def numbers (y : Par t π → A) : A :=
  ∏ c : Tr P, tr (parG t π y).adjugate (parK t π y) (parB t π y)
    (zt c.1).1 (zt c.1).2.1 (zt c.1).2.2

theorem map_numbers (φ : A →+* B) (y : Par t π → A) :
    φ (numbers P y) = numbers P (φ ∘ y) := by
  have eA : (parG t π y).adjugate.map φ = (parG t π (φ ∘ y)).adjugate := by
    have := RingHom.map_adjugate φ (parG t π y)
    rwa [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_parG] at this
  unfold numbers
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [map_tr, eA, map_parK]; rfl

theorem isUnit_unframe [Algebra ℚ A] (y : Par t π → A) (hg : IsUnit (parG t π y).det)
    (h : IsUnit (numbers P y)) (c : Tr P) :
    IsUnit (unframe y (zt c.1).1 (zt c.1).2.1 (zt c.1).2.2) := by
  rw [unframe, Matrix.inv_def, tr_smul]
  exact (hg.ringInverse.pow 2).mul (IsUnit.prod_univ_iff.mp h c)
end

/-! ### The correspondence -/

section
variable {m : ℕ} {K : Matrix (Tri n) (Fin m) ℚ} {R : Matrix (Fin m) (Tri n) ℚ}
  {rows : Tri n → Fin 3 → Fin r} {A : Type} [CommRing A] [Algebra ℚ A]

theorem minors_of_sol {x : (Fin n × Fin r) → A} (hE : Sol (collEqs P t) A x) :
    (∀ i, x (i, t i) = 1) ∧
    ∀ i j k, Collinear3 P i j k → ∀ ν, mn3 (fun i ν ↦ x (i, ν)) i j k ν = 0 := by
  constructor
  · intro i
    have := hE _ (.inl ⟨i, rfl⟩)
    simpa [sub_eq_zero] using this
  · intro i j k col ν
    have := hE _ (.inr ⟨i, j, k, col, ν, rfl⟩)
    rw [AlgHom.map_det] at this
    rw [mn3, ← this]
    congr 1
    ext a b
    simp

theorem sol_of_minors {x : (Fin n × Fin r) → A} (h1 : ∀ i, x (i, t i) = 1)
    (h2 : ∀ i j k, Collinear3 P i j k → ∀ ν, mn3 (fun i ν ↦ x (i, ν)) i j k ν = 0) :
    Sol (collEqs P t) A x := by
  rintro f (⟨i, rfl⟩ | ⟨i, j, k, col, ν, rfl⟩)
  · simp [h1]
  · rw [AlgHom.map_det, ← h2 i j k col ν, mn3]
    congr 1
    ext a b
    simp

theorem to_law (Sp : Split n m K R) (x : (Fin n × Fin r) ⊕ Rho P m → A)
    (hE : Sol (collEqs P t) A (x ∘ Sum.inl)) (hk : IsUnit (kX x).det)
    (hg : IsUnit (gX x).det) (hu : Units P π rows (pX x)) :
    Sol (pull (frame t π) (lawEqs ℚ (Ix n) (Ix n) (Fin r))) A (F π x K) ∧ G (t := t) R (F (t := t) π x K) = x := by
  obtain ⟨h1, h2⟩ := minors_of_sol hE
  have eP : parP t π (F π x K) = pX x := parP_F π x K h1
  have eU : unframe (F π (t := t) x K) = betaX π x K := by
    have : parB t π (F π x K) = tr (gX x) (kX x)⁻¹ (betaX π x K) := rfl
    rw [unframe, parG_F, parK_F, this, tr_tr, nonsing_inv_mul _ hg, mul_nonsing_inv _ hk, tr_one]
  constructor
  · rw [sol_iff _ (fun _ ↦ rfl) (by rwa [parG_F]) (by rwa [parK_F]), eP, eU]
    exact good_beta Sp hu h2 _ _
  · obtain ⟨f1, f2⟩ := free_beta (π := π) (p := pX x) Sp (aX x) (cX x)
    funext q
    rcases q with q | q | q | q | c
    · exact congrFun (congrFun eP q.1) q.2
    · rfl
    · change parK t π (F π x K) q.1.1 q.1.2 = _
      rw [parK_F]
      simp only [kX, Matrix.of_apply, dite_eq_left q.2]
    · change (mA A R *ᵥ low (unframe (F π x K))) q = _
      rw [eU]
      exact congrFun f1 q
    · change unframe (F π x K) c.1.1 c.1.2.1 c.1.2.2 = _
      rw [eU]
      exact congrFun f2 c

theorem of_law (S : Setup P t π b L) (Sp : Split n m K R) (y : Par t π → A)
    (hy : Sol (pull (frame t π) (lawEqs ℚ (Ix n) (Ix n) (Fin r))) A y)
    (hz : ∀ q, y (.inr (.inr (.inr (.inr q)))) = 0) (hg : IsUnit (parG t π y).det)
    (hk : IsUnit (parK t π y).det) (hu : Units P π rows (parP t π y))
    (hn : IsUnit (numbers P y)) :
    Sol (collEqs P t) A (G (P := P) R y ∘ Sum.inl) ∧ F π (G (P := P) R y) K = y := by
  have good := (sol_iff y hz hg hk).mp hy
  have hp1 : ∀ i, parP t π y i (t i) = 1 := by intro i; simp [parP]
  have hc := minors_zero S good (isUnit_unframe y hg hn)
  constructor
  · exact sol_of_minors hp1 hc
  have eb : betaX π (G (P := P) R y) K = unframe y := beta_eq Sp good hp1 hu hc
  have eF : ∀ u v w, tr (gX (G (P := P) R y)) (kX (G (P := P) R y))⁻¹
      (betaX π (G (P := P) R y) K) u v w = parB t π y u v w := by
    intro u v w
    have : gX (G (P := P) R y) = parG t π y := rfl
    rw [eb, this, kX_G, unframe_back y hg hk]
  funext q
  rcases q with ⟨u, v, w⟩ | q | q | q | q
  · exact eF u v w
  · change parP t π y q.1.1 q.1.2 = _
    simp only [parP, dite_eq_left q.2]
  · rfl
  · change kX (G (P := P) R y) q.1.1 q.1.2 = _
    rw [kX_G]
    simp only [parK, Matrix.of_apply, dite_eq_left q.2]
  · exact (hz q).symm

/-- The marked brackets satisfy the equations without frames. -/
theorem good_mark (S : Setup P t π b L) : Good P (markB b L) := by
  have bl : ∀ u v w : Ix n, markB b L u v w =
      (if h : u.1 = w.1 ∧ v.1 = w.1 then
        b w.1 w.2 (Fin.cast (by rw [h.1]) u.2) (Fin.cast (by rw [h.2]) v.2) else 0) +
      if u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0 then L u.1 v.1 w.1 else 0 := fun _ _ _ ↦ rfl
  refine ⟨fun u w ↦ ?_, fun u v w ↦ ?_, fun u v w ν ↦ ?_⟩
  · rw [bl, L_self S]
    simp [(S.block _).diag]
  · rw [bl, bl]
    have hb : (if h : u.1 = w.1 ∧ v.1 = w.1 then
          b w.1 w.2 (Fin.cast (by rw [h.1]) u.2) (Fin.cast (by rw [h.2]) v.2) else 0) +
        (if h : v.1 = w.1 ∧ u.1 = w.1 then
          b w.1 w.2 (Fin.cast (by rw [h.1]) v.2) (Fin.cast (by rw [h.2]) u.2) else 0) = 0 := by
      by_cases h : u.1 = w.1 ∧ v.1 = w.1
      · rw [dite_eq_left h, dite_eq_left h.symm, (S.block _).alt, neg_add_cancel]
      · rw [dite_eq_right h, dite_eq_right fun e ↦ h e.symm, add_zero]
    have e : (v.2.val = 0 ∧ u.2.val = 0 ∧ w.2.val = 0) =
        (u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0) := propext and_left_comm
    have hL : (if u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0 then L u.1 v.1 w.1 else 0) +
        (if v.2.val = 0 ∧ u.2.val = 0 ∧ w.2.val = 0 then L v.1 u.1 w.1 else 0) = 0 := by
      simp only [e, S.rel.alt v.1]
      split_ifs <;> simp
    linear_combination hb + hL
  · have hb : ∀ u v w : Ix n, (if h : v.1 = u.1 ∧ w.1 = u.1 then
          b u.1 u.2 (Fin.cast (by rw [h.1]) v.2) (Fin.cast (by rw [h.2]) w.2) else 0) * P u.1 ν +
        (if h : w.1 = v.1 ∧ u.1 = v.1 then
          b v.1 v.2 (Fin.cast (by rw [h.1]) w.2) (Fin.cast (by rw [h.2]) u.2) else 0) * P v.1 ν +
        (if h : u.1 = w.1 ∧ v.1 = w.1 then
          b w.1 w.2 (Fin.cast (by rw [h.1]) u.2) (Fin.cast (by rw [h.2]) v.2) else 0) * P w.1 ν
          = 0 := by
      rintro ⟨i, a⟩ ⟨j, c⟩ ⟨k, d⟩
      by_cases h : i = j ∧ j = k
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, dite_true, Fin.cast_refl, id_eq]
        linear_combination P i ν * (S.block i).one a c d
      · have h1 : ¬(j = i ∧ k = i) := fun e ↦ h ⟨e.1.symm, e.1.trans e.2.symm⟩
        have h2 : ¬(k = j ∧ i = j) := fun e ↦ h ⟨e.2, e.1.symm⟩
        have h3 : ¬(i = k ∧ j = k) := fun e ↦ h ⟨e.1.trans e.2.symm, e.2⟩
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
        ring
    have hL : (if v.2.val = 0 ∧ w.2.val = 0 ∧ u.2.val = 0 then L v.1 w.1 u.1 else 0) * P u.1 ν +
        (if w.2.val = 0 ∧ u.2.val = 0 ∧ v.2.val = 0 then L w.1 u.1 v.1 else 0) * P v.1 ν +
        (if u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0 then L u.1 v.1 w.1 else 0) * P w.1 ν = 0 := by
      by_cases h : u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0
      · obtain ⟨h1, h2, h3⟩ := h
        simp only [h1, h2, h3, and_self, ite_true]
        exact S.rel.rel _ _ _ _
      · rw [ite_eq_right fun e ↦ h ⟨e.2.2, e.1, e.2.1⟩,
          ite_eq_right fun e ↦ h ⟨e.2.1, e.2.2, e.1⟩, ite_eq_right h]
        ring
    unfold Res.jac
    rw [bl, bl, bl]
    linear_combination hb u v w + hL
end

end

end Res

open Res in
theorem residual : Residual := by
  intro n r P t π b L S
  classical
  obtain ⟨m, K, R, Sp⟩ := exists_split n
  obtain ⟨δ0, h0, kill⟩ := killZ S
  have hr : ∀ c : Tri n, ∃ ν : Fin 3 → Fin r, c.1.1 < c.2.1.1 ∧ c.2.1.1 < c.2.2.1 ∧
      ¬Collinear3 P c.1.1 c.2.1.1 c.2.2.1 → mn3 P c.1.1 c.2.1.1 c.2.2.1 ν ≠ 0 := by
    intro c
    by_cases h : c.1.1 < c.2.1.1 ∧ c.2.1.1 < c.2.2.1 ∧ ¬Collinear3 P c.1.1 c.2.1.1 c.2.2.1
    · obtain ⟨h1, h2, h3⟩ := h
      have li : LinearIndependent ℚ ![P c.1.1, P c.2.1.1, P c.2.2.1] := by
        by_contra hl
        exact h3 ⟨h1.ne, h2.ne, (h1.trans h2).ne, hl⟩
      obtain ⟨ν, hν⟩ := exists_mn3 P _ _ _ li
      exact ⟨ν, fun _ ↦ hν⟩
    · have : Nonempty (Fin r) := ⟨t c.1.1⟩
      exact ⟨fun _ ↦ Classical.arbitrary _, fun e ↦ absurd e h⟩
  choose rows hrows using hr
  -- the values at the mark
  let y0 := mark P t π b L
  have eG : parG t π y0 = 1 := by
    ext v w; simp [parG, y0, mark, Matrix.one_apply]
  have eK : parK t π y0 = 1 := by
    ext v w
    simp only [parK, y0, mark, Matrix.one_apply, Matrix.of_apply]
    split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd rfl h1)
  have eP : parP t π y0 = P := by
    funext i ν
    unfold parP
    split_ifs with h
    · rfl
    · rw [not_not.mp h, S.config.norm]
  have eB : parB t π y0 = markB b L := rfl
  have hz0 : ∀ q, y0 (.inr (.inr (.inr (.inr q)))) = 0 := fun _ ↦ rfl
  have g0 : IsUnit (parG t π y0).det := by rw [eG, det_one]; exact isUnit_one
  have k0 : IsUnit (parK t π y0).det := by rw [eK, det_one]; exact isUnit_one
  have two0 : ∀ i j, i ≠ j → IsUnit (mn P (π i j) i j) :=
    fun i j h ↦ isUnit_iff_ne_zero.mpr (S.rows i j h)
  have u0 : Units P π rows (parP t π y0) := by
    rw [eP]
    exact ⟨two0, fun u v w h1 h2 col ↦
      isUnit_iff_ne_zero.mpr (hrows (u, v, w) ⟨h1, h2, col⟩)⟩
  have eU : unframe y0 = markB b L := by
    rw [unframe, eG, eK, eB, inv_one, tr_one]
  have sol0 : Sol (pull (frame t π) (lawEqs ℚ (Ix n) (Ix n) (Fin r))) ℚ y0 := by
    rw [sol_iff y0 hz0 g0 k0, eP, eU]
    exact good_mark S
  have n0 : IsUnit (numbers P y0) := by
    refine IsUnit.prod_univ_iff.mpr fun c ↦ isUnit_iff_ne_zero.mpr ?_
    obtain ⟨⟨u, v, w⟩, h1, h2, col⟩ := c
    rw [eG, eK, eB, adjugate_one, tr_one]
    have : markB b L (zt (u, v, w)).1 (zt (u, v, w)).2.1 (zt (u, v, w)).2.2 = L u.1 v.1 w.1 := by
      unfold markB zt
      rw [dite_eq_right (fun e ↦ (h1.trans h2).ne e.1), zero_add]
      exact ite_eq_left ⟨rfl, rfl, rfl⟩
    rw [this]
    exact (S.rel.supp _ _ _).mpr col
  obtain ⟨c1, c2⟩ := of_law S Sp y0 sol0 hz0 g0 k0 u0 n0
  have hP0 : Sol (collEqs P t) ℚ fun q ↦ P q.1 q.2 := by
    have : G (P := P) R y0 ∘ Sum.inl = fun q : Fin n × Fin r ↦ P q.1 q.2 := by
      funext q
      change parP t π y0 q.1 q.2 = _
      rw [eP]
    rwa [this] at c1
  -- the two polynomials
  let X1 : (Fin n × Fin r) ⊕ Rho P m → MvPolynomial ((Fin n × Fin r) ⊕ Rho P m) ℚ := X
  let X2 : Par t π → MvPolynomial (Par t π) ℚ := X
  let δ := (kX X1).det * pairs π (pX X1)
  let δ' := δ0 * (parG t π X2).det * (parK t π X2).det * pairs π (parP t π X2) *
    triples P rows (parP t π X2) * numbers P X2
  have evδ : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : (Fin n × Fin r) ⊕ Rho P m → A),
      aeval x δ = (kX x).det * pairs π (pX x) := by
    intro A _ _ x
    let φ := (aeval x : MvPolynomial _ ℚ →ₐ[ℚ] A).toRingHom
    have φX : (φ : _ → A) ∘ X1 = x := by ext i; exact aeval_X x i
    change φ δ = _
    have ep : (fun i ν ↦ φ (pX X1 i ν)) = pX x := by
      funext i ν; exact aeval_X x _
    rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_kX, map_pairs, φX, ep]
  have evδ' : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : Par t π → A),
      aeval y δ' = aeval y δ0 * (parG t π y).det * (parK t π y).det * pairs π (parP t π y) *
        triples P rows (parP t π y) * numbers P y := by
    intro A _ _ y
    let φ := (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] A).toRingHom
    have φX : (φ : _ → A) ∘ X2 = y := by ext i; exact aeval_X y i
    change φ δ' = _
    have ep : (fun i ν ↦ φ (parP t π X2 i ν)) = parP t π y := by
      funext i ν; rw [map_parP, φX]
    simp only [δ', map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_parG, map_parK,
      map_pairs, map_triples, map_numbers, φX, ep]
    rfl
  have good : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : Par t π → A), IsUnit (aeval y δ') →
      IsUnit (aeval y δ0) ∧ IsUnit (parG t π y).det ∧ IsUnit (parK t π y).det ∧
        Units P π rows (parP t π y) ∧ IsUnit (numbers P y) := by
    intro A _ _ y u
    rw [evδ'] at u
    simp only [IsUnit.mul_iff] at u
    obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := u
    exact ⟨a1, a2, a3, ⟨isUnit_pairs.mp a4, isUnit_triples a5⟩, a6⟩
  have goodF : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : (Fin n × Fin r) ⊕ Rho P m → A),
      IsUnit (aeval x δ) → IsUnit (kX x).det ∧ ∀ i j, i ≠ j → IsUnit (mn (pX x) (π i j) i j) := by
    intro A _ _ x u
    rw [evδ, IsUnit.mul_iff] at u
    exact ⟨u.1, isUnit_pairs.mp u.2⟩
  let c : Rho P m → ℚ := fun j ↦ G (P := P) R y0 (.inr j)
  have ec : Sum.elim (fun q : Fin n × Fin r ↦ P q.1 q.2) c = G R y0 := by
    funext q
    rcases q with q | q
    · change _ = parP t π y0 q.1 q.2
      rw [eP]; rfl
    · rfl
  have hδ : aeval (Sum.elim (fun q : Fin n × Fin r ↦ P q.1 q.2) c) δ ≠ 0 := by
    refine IsUnit.ne_zero ?_
    have ep : pX (G (P := P) R y0) = parP t π y0 := rfl
    rw [ec, evδ, kX_G, ep, IsUnit.mul_iff]
    exact ⟨k0, isUnit_pairs.mpr u0.two⟩
  have hδ' : aeval y0 δ' ≠ 0 := by
    refine IsUnit.ne_zero ?_
    rw [evδ']
    exact ((((((isUnit_iff_ne_zero.mpr h0).mul g0).mul k0).mul (isUnit_pairs.mpr u0.two)).mul
      (IsUnit.prod_univ_iff.mpr fun c ↦ by
        split_ifs with h
        · exact u0.three c.1 c.2.1 c.2.2 h.1 h.2.1 h.2.2
        · exact isUnit_one)).mul n0)
  refine ⟨Fintype.card (Rho P m), hP0, sol0, ?_⟩
  refine locIso_of_maps δ δ' (fun A _ _ x ↦ F π x K) (fun A _ _ y ↦ G R y) ?_ ?_ ?_ ?_
    hP0 sol0 c hδ hδ' (by rw [ec]; exact c2)
  · intro A _ _ x hE u u'
    obtain ⟨hk, -⟩ := goodF A x u
    obtain ⟨-, hg, -, hun, -⟩ := good A _ u'
    have e := (minors_of_sol hE).1
    rw [parP_F π x K e] at hun
    exact to_law Sp x hE hk hg hun
  · intro A _ _ y hy u' _
    obtain ⟨a0, hg, hk, hun, hn⟩ := good A y u'
    exact of_law S Sp y hy (kill A y hy a0) hg hk hun hn
  · intro A B _ _ _ _ φ x u
    obtain ⟨hk, hm⟩ := goodF A x u
    exact map_F x φ hk hm
  · intro A B _ _ _ _ φ y u
    exact map_G R y φ (good A y u).2.1

end Threshold
