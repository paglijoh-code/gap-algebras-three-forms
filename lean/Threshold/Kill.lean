import Threshold.Indep
import Threshold.Unframe

/-! Near the mark the transverse coordinates of a solution vanish. The Jacobi identity gives
equations linear in `z`, in which `p ⊗ 1` cancels, and these are injective at the mark. -/

open MvPolynomial

namespace Threshold

variable {n r : ℕ}

section
variable {t : Fin n → Fin r} {π : Fin n → Fin n → Fin r × Fin r}
  {A A' : Type} [CommRing A] [CommRing A']

/-- The transverse part as an array. -/
def zarr (z : {q // Slice t π q} → A) (v w : Ix n) (ν : Fin r) : A :=
  if h : Slice t π (v, w, ν) then z ⟨_, h⟩ else 0

/-- The equations linear in `z`. In one block the multiple of row `t i` is subtracted, and in two
blocks the vectors `p i`, `p j` are removed by a determinant. -/
def killEq (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r) (p : Fin n → Fin r → A)
    (β : Ix n → Ix n → Ix n → A) (z : Ix n → Ix n → Fin r → A)
    (m : Ix n × Ix n × Ix n × Fin r) : A :=
  let Z := cyc β z m.1 m.2.1 m.2.2.1
  let ν := m.2.2.2
  let i := m.2.1.1
  let j := m.1.1
  let a := (π j i).1
  let b := (π j i).2
  if i = m.2.2.1.1 then
    if j = i then Z ν - p i ν * Z (t i)
    else (p j a * p i b - p j b * p i a) * Z ν - (p j a * p i ν - p j ν * p i a) * Z b +
      (p j b * p i ν - p j ν * p i b) * Z a
  else 0

theorem map_cyc (φ : A →+* A') (β : Ix n → Ix n → Ix n → A) (z : Ix n → Ix n → Fin r → A) (u v w ν) :
    φ (cyc β z u v w ν) = cyc (fun a b c ↦ φ (β a b c)) (fun a b c ↦ φ (z a b c)) u v w ν := by
  simp [cyc]

theorem map_killEq (φ : A →+* A') (p : Fin n → Fin r → A) (β : Ix n → Ix n → Ix n → A)
    (z : Ix n → Ix n → Fin r → A) (m) :
    φ (killEq t π p β z m) =
      killEq t π (fun i ν ↦ φ (p i ν)) (fun a b c ↦ φ (β a b c)) (fun a b c ↦ φ (z a b c)) m := by
  unfold killEq
  simp only
  split_ifs <;> simp [map_cyc]

theorem cyc_lin {Q : Type} [Fintype Q] (β : Ix n → Ix n → Ix n → A)
    (e : Q → Ix n → Ix n → Fin r → A) (z : Q → A) (u v w ν) :
    cyc β (fun a b c ↦ ∑ q, e q a b c * z q) u v w ν = ∑ q, cyc β (e q) u v w ν * z q := by
  simp only [cyc, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring

theorem killEq_lin {Q : Type} [Fintype Q] (p : Fin n → Fin r → A) (β : Ix n → Ix n → Ix n → A)
    (e : Q → Ix n → Ix n → Fin r → A) (z : Q → A) (m) :
    killEq t π p β (fun a b c ↦ ∑ q, e q a b c * z q) m = ∑ q, killEq t π p β (e q) m * z q := by
  unfold killEq
  simp only [cyc_lin]
  split_ifs
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  · simp

theorem zarr_eq_sum (z : {q // Slice t π q} → A) :
    zarr z = fun a b c ↦ ∑ q, zarr (Pi.single q 1) a b c * z q := by
  ext a b c
  unfold zarr
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h⟩]
    · simp
    · intro q _ hq; simp [Pi.single_eq_of_ne hq.symm]
    · simp
  · simp

/-- The Jacobi identity implies the linear equations. -/
theorem killEq_eq_zero (p : Fin n → Fin r → A) (hp : ∀ i, p i (t i) = 1)
    (β : Ix n → Ix n → Ix n → A) (z : Ix n → Ix n → Fin r → A)
    (h : ∀ u v w ν, cyc β (fun a b ν ↦ (if a = b then p a.1 ν else 0) + z a b ν) u v w ν = 0) (m) :
    killEq t π p β z m = 0 := by
  have h' : ∀ u v w ν, β v w u * p u.1 ν + β w u v * p v.1 ν + β u v w * p w.1 ν +
      cyc β z u v w ν = 0 := by
    intro u v w ν
    rw [← h u v w ν]
    simp only [cyc, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  obtain ⟨u, v, w, ν⟩ := m
  unfold killEq
  simp only
  split_ifs with h1 h2
  · have e1 := h' u v w ν
    have e2 := h' u v w (t v.1)
    rw [h2, ← h1] at e1 e2
    rw [hp] at e2
    linear_combination e1 - p v.1 ν * e2
  · have e1 := h' u v w ν
    have e2 := h' u v w (π u.1 v.1).1
    have e3 := h' u v w (π u.1 v.1).2
    rw [← h1] at e1 e2 e3
    linear_combination (p u.1 (π u.1 v.1).1 * p v.1 (π u.1 v.1).2 -
      p u.1 (π u.1 v.1).2 * p v.1 (π u.1 v.1).1) * e1 -
      (p u.1 (π u.1 v.1).1 * p v.1 ν - p u.1 ν * p v.1 (π u.1 v.1).1) * e3 +
      (p u.1 (π u.1 v.1).2 * p v.1 ν - p u.1 ν * p v.1 (π u.1 v.1).2) * e2
  · rfl
end

/-! ### The system at the mark -/

section
variable {P : Fin n → Fin r → ℚ} {t : Fin n → Fin r} {π : Fin n → Fin n → Fin r × Fin r}
  {b : ∀ i : Fin n, Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) → ℚ}
  {L : Fin n → Fin n → Fin n → ℚ}

theorem L_self (S : Setup P t π b L) (i k : Fin n) : L i i k = 0 := by
  have := S.rel.alt i i k; linarith

theorem L_right (S : Setup P t π b L) (i k : Fin n) : L i k k = 0 := by
  by_contra h
  exact ((S.rel.supp i k k).mp h).2.1 rfl

/-- In one block the marked bracket is the block. -/
theorem sum_same (S : Setup P t π b L) (i : Fin n) (e e' : Fin (9 * (i.val + 1))) (f : Ix n → ℚ) :
    ∑ c, markB b L ⟨i, e⟩ ⟨i, e'⟩ c * f c = ∑ a, b i a e e' * f ⟨i, a⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [markB, L_self S]
  · intro k _ hk
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp [markB, L_self S, hk.symm]
  · simp

/-- In two different blocks it is the link. -/
theorem markB_ne {u v w : Ix n} (h : u.1 ≠ v.1)
    (h' : markB b L u v w ≠ 0) :
    u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0 ∧ L u.1 v.1 w.1 ≠ 0 := by
  unfold markB at h'
  rw [dite_eq_right (fun e ↦ h (e.1.trans e.2.symm)), zero_add] at h'
  split_ifs at h' with e
  · exact ⟨e.1, e.2.1, e.2.2, h'⟩
  · exact absurd rfl h'

theorem zarr_row (z : {q // Slice t π q} → ℚ) (i : Fin n) (e a) :
    zarr z ⟨i, e⟩ ⟨i, a⟩ (t i) = 0 := by
  simp [zarr, Slice]

theorem zarr_row1 (z : {q // Slice t π q} → ℚ) {i j : Fin n} (h : j ≠ i) (e a) :
    zarr z ⟨j, e⟩ ⟨i, a⟩ (π j i).1 = 0 := by
  simp [zarr, Slice, h]

theorem zarr_row2 (z : {q // Slice t π q} → ℚ) {i j : Fin n} (h : j ≠ i) (e a) :
    zarr z ⟨j, e⟩ ⟨i, a⟩ (π j i).2 = 0 := by
  simp [zarr, Slice, h]

theorem nontriv (i : Fin n) : Nontrivial (Fin (9 * (i.val + 1))) :=
  Fin.nontrivial_iff_two_le.mpr (by omega)

theorem mark_diag (S : Setup P t π b L) (z : {q // Slice t π q} → ℚ)
    (h : ∀ m, killEq t π P (markB b L) (zarr z) m = 0) (i : Fin n) (e a ν) :
    zarr z ⟨i, e⟩ ⟨i, a⟩ ν = 0 := by
  have key : ∀ x y w ν, cyc (markB b L) (zarr z) ⟨i, x⟩ ⟨i, y⟩ ⟨i, w⟩ ν =
      ∑ c, (zarr z ⟨i, x⟩ ⟨i, c⟩ ν * b i c y w + zarr z ⟨i, y⟩ ⟨i, c⟩ ν * b i c w x +
        zarr z ⟨i, w⟩ ⟨i, c⟩ ν * b i c x y) := by
    intro x y w ν
    simp only [cyc, Finset.sum_add_distrib, sum_same S]
    simp only [mul_comm]
  obtain ⟨c, hc⟩ := (S.block i).ker (fun e a ↦ zarr z ⟨i, e⟩ ⟨i, a⟩ ν) fun x y w ↦ by
    have := h (⟨i, x⟩, ⟨i, y⟩, ⟨i, w⟩, ν)
    simp only [killEq, ite_true, key, zarr_row] at this
    simpa using this
  have c0 : c = 0 := by
    have := hc ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [ite_eq_left rfl] at this
    rw [← this]
    simp [zarr, Slice]
  rw [hc, c0]; simp

theorem mark_off (S : Setup P t π b L) (z : {q // Slice t π q} → ℚ)
    (h : ∀ m, killEq t π P (markB b L) (zarr z) m = 0) {i j : Fin n} (hij : j ≠ i)
    (x : Fin (9 * (j.val + 1)))
    (hz : ∀ (e e' : Fin (9 * (i.val + 1))) c ν, e ≠ e' →
      markB b L ⟨i, e'⟩ ⟨j, x⟩ c * zarr z ⟨i, e⟩ c ν = 0) (a ν) :
    zarr z ⟨j, x⟩ ⟨i, a⟩ ν = 0 := by
  have := nontriv i
  refine congrFun ((S.block i).indep (fun a ↦ zarr z ⟨j, x⟩ ⟨i, a⟩ ν) fun e e' ↦ ?_) a
  by_cases he : e = e'
  · subst he; simp [(S.block i).diag]
  have alt : ∀ c, markB b L ⟨j, x⟩ ⟨i, e⟩ c = -markB b L ⟨i, e⟩ ⟨j, x⟩ c := by
    intro c
    unfold markB
    rw [dite_eq_right (fun h ↦ hij (h.1.trans h.2.symm)), dite_eq_right (fun h ↦ hij (h.2.trans h.1.symm))]
    simp only [zero_add]
    rw [S.rel.alt j i]
    split_ifs <;> first | rfl | (exfalso; tauto)
  have key : ∀ ν, cyc (markB b L) (zarr z) ⟨j, x⟩ ⟨i, e⟩ ⟨i, e'⟩ ν =
      ∑ a, zarr z ⟨j, x⟩ ⟨i, a⟩ ν * b i a e e' := by
    intro ν
    simp only [cyc, sum_same S, alt, hz _ _ _ _ he, neg_mul, hz _ _ _ _ (Ne.symm he), neg_zero,
      add_zero]
    simp only [mul_comm]
  have := h (⟨j, x⟩, ⟨i, e⟩, ⟨i, e'⟩, ν)
  simp only [killEq, ite_true, ite_eq_right hij, key, zarr_row1 z hij, zarr_row2 z hij] at this
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, add_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (S.rows j i hij)

theorem mark_kill (S : Setup P t π b L) (z : {q // Slice t π q} → ℚ)
    (h : ∀ m, killEq t π P (markB b L) (zarr z) m = 0) : z = 0 := by
  have first : ∀ (i j : Fin n), j ≠ i → ∀ x : Fin (9 * (j.val + 1)), x.val ≠ 0 → ∀ a ν,
      zarr z ⟨j, x⟩ ⟨i, a⟩ ν = 0 := by
    intro i j hij x hx
    refine mark_off S z h hij x fun e e' c ν _ ↦ ?_
    rw [mul_eq_zero]; left
    by_contra hb
    exact hx (markB_ne (Ne.symm hij) hb).2.1
  have all : ∀ v w ν, zarr z v w ν = 0 := by
    rintro ⟨j, x⟩ ⟨i, a⟩ ν
    by_cases hij : j = i
    · subst hij; exact mark_diag S z h _ _ _ _
    by_cases hx : x.val = 0
    · refine mark_off S z h hij x (fun e e' c ν he ↦ ?_) a ν
      by_cases hb : markB b L ⟨i, e'⟩ ⟨j, x⟩ c = 0
      · rw [hb, zero_mul]
      obtain ⟨h1, -, -, h4⟩ := markB_ne (Ne.symm hij) hb
      have hc : i ≠ c.1 := ((S.rel.supp _ _ _).mp h4).2.2.1
      rw [first c.1 i hc e (fun h0 ↦ he (Fin.ext (h0.trans h1.symm))) c.2 ν, mul_zero]
    · exact first i j hij x hx a ν
  ext ⟨⟨v, w, ν⟩, hq⟩
  have := all v w ν
  rwa [zarr, dite_eq_left hq] at this

end

/-! ### The statement -/

theorem killZ : KillZ := by
  intro n r P t π b L S
  let R := MvPolynomial (Par t π) ℚ
  let x := mark P t π b L
  let βX : Ix n → Ix n → Ix n → R :=
    tr (parG t π (X : Par t π → R)).adjugate (parK t π X) (parB t π X)
  have hP : ∀ {B : Type} [CommRing B] (y : Par t π → B) i, parP t π y i (t i) = 1 := by
    intro B _ y i; simp [parP]
  -- values at the mark
  have eG : (parG t π (X : Par t π → R)).map (eval x) = 1 := by
    rw [map_parG]; ext v w; simp [parG, x, mark, Matrix.one_apply]
  have eK : (parK t π (X : Par t π → R)).map (eval x) = 1 := by
    rw [map_parK]; ext v w; simp only [parK, x, mark, Matrix.one_apply, Matrix.of_apply,
      Function.comp_apply, eval_X]
    split_ifs with h1 h2 <;> first | rfl | (subst h2; exact absurd rfl h1)
  have eP : ∀ i ν, eval x (parP t π (X : Par t π → R) i ν) = P i ν := by
    intro i ν
    rw [map_parP]; simp only [parP, x, mark, Function.comp_apply, eval_X]
    split_ifs with h
    · rfl
    · rw [not_not.mp h, S.config.norm]
  have eβ : ∀ a b' c, eval x (βX a b' c) = markB b L a b' c := by
    intro a b' c
    have h1 : ∀ i j, eval x ((parG t π (X : Par t π → R)).adjugate i j) = (1 : Matrix _ _ ℚ) i j := by
      intro i j
      have := RingHom.map_adjugate (eval x) (parG t π (X : Par t π → R))
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, eG, Matrix.adjugate_one] at this
      exact congrFun (congrFun this i) j
    have h2 : ∀ i j, eval x (parK t π (X : Par t π → R) i j) = (1 : Matrix _ _ ℚ) i j :=
      fun i j ↦ congrFun (congrFun eK i) j
    simp [βX, tr, h1, h2, parB, x, mark, Matrix.one_apply]
  -- the linear system
  obtain ⟨δ, h0, hδ⟩ := exists_unit_of_injective
    (fun m (q : {q // Slice t π q}) ↦ killEq t π (parP t π (X : Par t π → R)) βX
      (zarr (Pi.single q 1)) m) x fun z hz ↦ by
    refine mark_kill S z fun m ↦ ?_
    rw [zarr_eq_sum z, killEq_lin, ← hz m]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_killEq]
    simp only [eP, eβ]
    congr 2
    ext a b' c; unfold zarr; split_ifs
    · by_cases hq : (⟨_, by assumption⟩ : {q // Slice t π q}) = q
      · subst hq; simp
      · simp [Pi.single_eq_of_ne hq]
    · simp
  refine ⟨δ * (parG t π (X : Par t π → R)).det, ?_, fun A _ _ y hy hu ↦ ?_⟩
  · rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, eG, Matrix.det_one, mul_one]; exact h0
  rw [map_mul, IsUnit.mul_iff] at hu
  let φ : R →+* A := (aeval y : R →ₐ[ℚ] A).toRingHom
  have φX : (φ : R → A) ∘ X = y := by ext i; exact aeval_X y i
  have hd : IsUnit (parG t π y).det := by
    have := hu.2
    change IsUnit (φ _) at this
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_parG, φX] at this
  have hz := hδ A y (fun q ↦ y (.inr (.inr (.inr (.inr q))))) hu.1 fun m ↦ ?_
  · exact fun q ↦ congrFun hz q
  rw [sol_pull_iff, sol_law_iff] at hy
  obtain ⟨-, -, hJ⟩ := hy
  let β := tr (parG t π y).adjugate (parK t π y) (parB t π y)
  have φβ : ∀ a b' c, φ (βX a b' c) = β a b' c := by
    intro a b' c
    have h1 : ∀ i j, φ ((parG t π (X : Par t π → R)).adjugate i j) = (parG t π y).adjugate i j := by
      intro i j
      have := RingHom.map_adjugate φ (parG t π (X : Par t π → R))
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_parG, φX] at this
      exact congrFun (congrFun this i) j
    have h2 : ∀ i j, φ (parK t π (X : Par t π → R) i j) = parK t π y i j := by
      intro i j
      have := map_parK (t := t) (π := π) φ X
      rw [φX] at this
      exact congrFun (congrFun this i) j
    have h3 : ∀ u v w, φ (parB t π (X : Par t π → R) u v w) = parB t π y u v w :=
      fun u v w ↦ aeval_X y _
    simp [βX, β, tr, h1, h2, h3]
  have hp : ∀ i ν, φ (parP t π (X : Par t π → R) i ν) = parP t π y i ν := by
    intro i ν; rw [map_parP, φX]
  have jac : ∀ u v w ν, cyc β (fun a c ν ↦ sliceC t π y ν a c) u v w ν = 0 := by
    intro u v w ν
    have := cyc_frame (Matrix.adjugate_mul (parG t π y)) (sliceC t π y) (parB t π y) (k := parK t π y)
      u v w ν
    rw [← hd.mul_right_inj (b := cyc β _ u v w ν), mul_zero]
    rw [← this]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    have := hJ u v w ν
    simp only [aeval_frame_inr, aeval_frame_inl] at this
    exact mul_eq_zero_of_right _ this
  have := killEq_eq_zero (π := π) (parP t π y) (hP y) β
    (zarr fun q ↦ y (.inr (.inr (.inr (.inr q))))) (fun u v w ν ↦ by
      refine Eq.trans ?_ (jac u v w ν)
      congr 1) m
  rw [zarr_eq_sum, killEq_lin] at this
  rw [← this]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  change φ _ = _
  rw [map_killEq]
  simp only [hp, φβ]
  congr 1
  ext a b' c; unfold zarr; split_ifs
  · by_cases hq : (⟨_, by assumption⟩ : {q // Slice t π q}) = q
    · subst hq; simp
    · simp [Pi.single_eq_of_ne hq]
  · simp

end Threshold
