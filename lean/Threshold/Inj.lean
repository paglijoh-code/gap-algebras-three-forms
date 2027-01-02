import Threshold.Kill
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Near the mark the frame map is injective on solutions in every field. The determinant of the
generic combination of the second brackets factors into powers of linear forms, which recovers the
points. The points then recover the two frames. -/

open MvPolynomial

namespace Threshold

variable {n r : ℕ} {K : Type} [Field K]

/-! ### The linear form of a point -/

/-- The linear form of a point. -/
noncomputable def ell (p : Fin n → Fin r → K) (i : Fin n) : MvPolynomial (Fin r) K :=
  ∑ ν, C (p i ν) * X ν

theorem coeff_ell (p : Fin n → Fin r → K) (i ν) : (ell p i).coeff (Finsupp.single ν 1) = p i ν := by
  classical
  simp [ell, coeff_X, Finsupp.single_left_inj]

theorem ell_prime {p : Fin n → Fin r → K} {t : Fin n → Fin r} (hp : ∀ i, p i (t i) = 1) (i) :
    Prime (ell p i) := by
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx ↦ ?_)
  · refine totalDegree_finsetSum_le fun ν _ ↦ (totalDegree_mul _ _).trans ?_
    simp
  · have := le_totalDegree (p := ell p i) (s := Finsupp.single (t i) 1)
      (by rw [mem_support_iff, coeff_ell, hp]; exact one_ne_zero)
    simpa using this
  · exact isUnit_of_dvd_one (by simpa only [coeff_ell, hp] using hx (Finsupp.single (t i) 1))

/-- The minor of two points in the rows `q`. -/
def minor {A : Type} [CommRing A] (p : Fin n → Fin r → A) (q : Fin r × Fin r) (i j : Fin n) : A :=
  p i q.1 * p j q.2 - p i q.2 * p j q.1

theorem eq_of_associated {p : Fin n → Fin r → K} {π : Fin n → Fin n → Fin r × Fin r}
    (hm : ∀ i j, i ≠ j → minor p (π i j) i j ≠ 0) {i j : Fin n}
    (h : Associated (ell p i) (ell p j)) : i = j := by
  by_contra hij
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have key : ∀ ν, p j ν = p i ν * c := by
    intro ν
    rw [← coeff_ell p j, ← hu, hc, mul_comm, coeff_C_mul, coeff_ell, mul_comm]
  refine hm i j hij ?_
  rw [minor, key, key]
  ring

/-! ### The points are recovered -/

section
variable {t : Fin n → Fin r} {π : Fin n → Fin n → Fin r × Fin r} {p p' : Fin n → Fin r → K}

theorem exists_ell_associated (hp : ∀ i, p i (t i) = 1) (hp' : ∀ i, p' i (t i) = 1)
    (hm : ∀ i j, i ≠ j → minor p' (π i j) i j ≠ 0) {a a' : K} (ha' : a' ≠ 0)
    (h : C a * ∏ i, ell p i ^ (9 * (i.val + 1)) = C a' * ∏ i, ell p' i ^ (9 * (i.val + 1)))
    (i : Fin n) : ∃ j, Associated (ell p i) (ell p' j) ∧ i ≤ j := by
  classical
  have pr := ell_prime hp i
  have hd : ell p i ^ (9 * (i.val + 1)) ∣ ∏ j, ell p' j ^ (9 * (j.val + 1)) := by
    refine ((ha'.isUnit.map C).dvd_mul_left).mp ?_
    rw [← h]
    exact (Finset.dvd_prod_of_mem (fun i ↦ ell p i ^ (9 * (i.val + 1)))
      (Finset.mem_univ i)).mul_left _
  have assoc : ∀ j, ell p i ∣ ell p' j → Associated (ell p i) (ell p' j) :=
    fun j hj ↦ pr.irreducible.associated_of_dvd (ell_prime hp' j).irreducible hj
  obtain ⟨j, -, hj⟩ := pr.exists_mem_finset_dvd
    ((dvd_pow_self (ell p i) (by omega : 9 * (i.val + 1) ≠ 0)).trans hd)
  have aj := assoc j (pr.dvd_of_dvd_pow hj)
  refine ⟨j, aj, ?_⟩
  have rest : ¬ell p i ∣ ∏ k ∈ Finset.univ.erase j, ell p' k ^ (9 * (k.val + 1)) := by
    intro hr
    obtain ⟨k, hk, hk'⟩ := pr.exists_mem_finset_dvd hr
    exact (Finset.mem_erase.mp hk).1
      (eq_of_associated hm ((assoc k (pr.dvd_of_dvd_pow hk')).symm.trans aj))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hd
  have := (pr.pow_dvd_of_dvd_mul_right _ rest hd).trans (aj.symm.pow_pow.dvd)
  rw [pow_dvd_pow_iff pr.ne_zero pr.not_isUnit] at this
  exact Fin.le_def.mpr (by omega)

/-- Equal determinants of the two generic combinations give equal points. -/
theorem points_eq (hp : ∀ i, p i (t i) = 1) (hp' : ∀ i, p' i (t i) = 1)
    (hm : ∀ i j, i ≠ j → minor p (π i j) i j ≠ 0)
    (hm' : ∀ i j, i ≠ j → minor p' (π i j) i j ≠ 0)
    {g g' k k' : Matrix (Ix n) (Ix n) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (hk : k.det ≠ 0)
    (hk' : k'.det ≠ 0)
    (h : ∀ ν, g * Matrix.diagonal (fun v ↦ p v.1 ν) * k =
      g' * Matrix.diagonal (fun v ↦ p' v.1 ν) * k') : p = p' := by
  have det : ∀ (p : Fin n → Fin r → K) (g k : Matrix (Ix n) (Ix n) K),
      (∑ ν, (X ν : MvPolynomial (Fin r) K) •
        (g * Matrix.diagonal (fun v : Ix n ↦ p v.1 ν) * k).map C).det =
      C (g.det * k.det) * ∏ i, ell p i ^ (9 * (i.val + 1)) := by
    intro p g k
    have e : ∑ ν, (X ν : MvPolynomial (Fin r) K) •
        (g * Matrix.diagonal (fun v : Ix n ↦ p v.1 ν) * k).map C =
        g.map C * Matrix.diagonal (fun v ↦ ell p v.1) * k.map C := by
      ext1 a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply (N := k.map C),
        Matrix.mul_apply (N := k), Matrix.mul_diagonal, smul_eq_mul, map_sum, map_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [ell, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    have ed : ∀ M : Matrix (Ix n) (Ix n) K,
        (M.map (C : K →+* MvPolynomial (Fin r) K)).det = C M.det :=
      fun M ↦ (RingHom.map_det C M).symm
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ed, ed, Fintype.prod_sigma, map_mul]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have eq : C (g.det * k.det) * ∏ i, ell p i ^ (9 * (i.val + 1)) =
      C (g'.det * k'.det) * ∏ i, ell p' i ^ (9 * (i.val + 1)) := by
    rw [← det, ← det]
    simp only [h]
  ext1 i
  obtain ⟨j, aj, hij⟩ := exists_ell_associated hp hp' hm' (mul_ne_zero hg' hk') eq i
  obtain ⟨l, al, hjl⟩ := exists_ell_associated hp' hp hm (mul_ne_zero hg hk) eq.symm j
  have hil : i = l := eq_of_associated hm (aj.trans al)
  obtain rfl : i = j := le_antisymm hij (hil ▸ hjl)
  obtain ⟨u, hu⟩ := aj
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have key : ∀ ν, p' i ν = p i ν * c := by
    intro ν
    rw [← coeff_ell p', ← hu, hc, mul_comm, coeff_C_mul, coeff_ell, mul_comm]
  have c1 : c = 1 := by simpa [hp, hp'] using (key (t i)).symm
  ext ν
  rw [key, c1, mul_one]

/-! ### The frames are recovered -/

/-- With the points fixed, frames with identity diagonal blocks are determined. -/
theorem frames_eq (hp : ∀ i, p i (t i) = 1) (hm : ∀ i j, i ≠ j → minor p (π i j) i j ≠ 0)
    {g g' k k' : Matrix (Ix n) (Ix n) K} (hg' : g'.det ≠ 0) (hk : k.det ≠ 0)
    (dk : ∀ v w : Ix n, v.1 = w.1 → k v w = (1 : Matrix (Ix n) (Ix n) K) v w)
    (dk' : ∀ v w : Ix n, v.1 = w.1 → k' v w = (1 : Matrix (Ix n) (Ix n) K) v w)
    (h : ∀ ν, g * Matrix.diagonal (fun v ↦ p v.1 ν) * k =
      g' * Matrix.diagonal (fun v ↦ p v.1 ν) * k') : g = g' ∧ k = k' := by
  have ug' : IsUnit g'.det := hg'.isUnit
  have uk : IsUnit k.det := hk.isUnit
  set G := g'⁻¹ * g with hG
  set H := k' * k⁻¹ with hH
  have gG : g' * G = g := by rw [hG, Matrix.mul_nonsing_inv_cancel_left _ _ ug']
  have Hk : H * k = k' := by rw [hH, Matrix.nonsing_inv_mul_cancel_right _ _ uk]
  have comm : ∀ ν, G * Matrix.diagonal (fun v ↦ p v.1 ν) =
      Matrix.diagonal (fun v ↦ p v.1 ν) * H := by
    intro ν
    have := congrArg (fun M ↦ g'⁻¹ * M * k⁻¹) (h ν)
    simpa only [hG, hH, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uk, Matrix.mul_one,
      Matrix.nonsing_inv_mul_cancel_left _ _ ug'] using this
  have ent : ∀ v w ν, G v w * p w.1 ν = p v.1 ν * H v w := by
    intro v w ν
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using congrFun (congrFun (comm ν) v) w
  have off : ∀ v w : Ix n, v.1 ≠ w.1 → G v w = 0 ∧ H v w = 0 := by
    intro v w hvw
    have e1 := ent v w (π v.1 w.1).1
    have e2 := ent v w (π v.1 w.1).2
    have hM := hm _ _ hvw
    unfold minor at hM
    constructor
    · refine (mul_eq_zero.mp ?_).resolve_right hM
      linear_combination p v.1 (π v.1 w.1).1 * e2 - p v.1 (π v.1 w.1).2 * e1
    · refine (mul_eq_zero.mp ?_).resolve_right hM
      linear_combination p w.1 (π v.1 w.1).1 * e2 - p w.1 (π v.1 w.1).2 * e1
  have GH : G = H := by
    ext v w
    by_cases hvw : v.1 = w.1
    · simpa only [← hvw, hp, mul_one, one_mul] using ent v w (t v.1)
    · rw [(off v w hvw).1, (off v w hvw).2]
  have H1 : H = 1 := by
    ext v w
    by_cases hvw : v.1 = w.1
    · rw [← dk' v w hvw, ← Hk, Matrix.mul_apply, Finset.sum_eq_single w]
      · rw [dk w w rfl, Matrix.one_apply_eq, mul_one]
      · intro u _ hu
        by_cases huw : u.1 = w.1
        · rw [dk u w huw, Matrix.one_apply_ne hu, mul_zero]
        · rw [(off v u fun e ↦ huw (e.symm.trans hvw)).2, zero_mul]
      · simp
    · rw [(off v w hvw).2, Matrix.one_apply_ne fun e ↦ hvw (congrArg Sigma.fst e)]
  refine ⟨?_, ?_⟩
  · rw [← gG, GH, H1, Matrix.mul_one]
  · rw [← Hk, H1, Matrix.one_mul]
end

/-! ### The statement -/

theorem frameInj : FrameInj := by
  intro n r P t π b L S
  obtain ⟨δ, h0, hδ⟩ := killZ S
  let R := MvPolynomial (Par t π) ℚ
  let x := mark P t π b L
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
  let m : R := ∏ i, ∏ j ∈ Finset.univ.erase i, minor (parP t π X) (π i j) i j
  have em : eval x m ≠ 0 := by
    simp only [m, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    simp only [minor, map_sub, map_mul, eP]
    exact S.rows i j (Finset.mem_erase.mp hj).1.symm
  refine ⟨δ * (parG t π (X : Par t π → R)).det * (parK t π X).det * m, ?_,
    fun K _ _ y y' hy hu hu' he ↦ ?_⟩
  · change eval x _ ≠ 0
    simp only [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, eG, eK, Matrix.det_one, mul_one]
    exact mul_ne_zero h0 em
  -- what the unit says about a solution
  have good : ∀ y : Par t π → K,
      Sol (lawEqs ℚ (Ix n) (Ix n) (Fin r)) K (fun i ↦ aeval y (frame t π i)) →
      aeval y (δ * (parG t π (X : Par t π → R)).det * (parK t π X).det * m) ≠ 0 →
      (parG t π y).det ≠ 0 ∧ (parK t π y).det ≠ 0 ∧
      (∀ i j, i ≠ j → minor (parP t π y) (π i j) i j ≠ 0) ∧
      (∀ q, y (.inr (.inr (.inr (.inr q)))) = 0) ∧
      ∀ ν, frameC t π y ν =
        parG t π y * Matrix.diagonal (fun v ↦ parP t π y v.1 ν) * parK t π y := by
    intro y hy hu
    let φ : R →+* K := (aeval y : R →ₐ[ℚ] K).toRingHom
    have φX : (φ : R → K) ∘ X = y := by ext i; exact aeval_X y i
    change φ _ ≠ 0 at hu
    simp only [map_mul, mul_ne_zero_iff] at hu
    obtain ⟨⟨⟨u1, u2⟩, u3⟩, u4⟩ := hu
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_parG, φX] at u2
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_parK, φX] at u3
    have hz := hδ K y ((sol_pull_iff _ _ y).mpr hy) (isUnit_iff_ne_zero.mpr u1)
    refine ⟨u2, u3, fun i j hij ↦ ?_, hz, fun ν ↦ ?_⟩
    · simp only [m, map_prod] at u4
      have := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp u4 i (Finset.mem_univ _)) j
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      simpa only [minor, map_sub, map_mul, map_parP, φX] using this
    · have Z : parZ t π y ν = 0 := by
        ext v w; simp [parZ, hz]
      rw [frameC, sliceC, Z, add_zero]
  obtain ⟨hg, hk, hm, hz, hC⟩ := good y hy hu
  obtain ⟨hg', hk', hm', hz', hC'⟩ := good y' (by simpa only [← he] using hy) hu'
  have hC2 : ∀ ν, frameC t π y ν = frameC t π y' ν := by
    intro ν; ext v w
    simpa only [aeval_frame_inr] using he (.inr (v, w, ν))
  have hp : parP t π y = parP t π y' :=
    points_eq (hP y) (hP y') hm hm' hg hg' hk hk' fun ν ↦ by rw [← hC, ← hC', hC2]
  have dk : ∀ (y : Par t π → K) (v w : Ix n), v.1 = w.1 →
      parK t π y v w = (1 : Matrix (Ix n) (Ix n) K) v w := by
    intro y v w h
    simp [parK, h, Matrix.one_apply]
  obtain ⟨eg, ek⟩ := frames_eq (hP y) hm hg' hk (dk y) (dk y') fun ν ↦ by
    rw [← hC, hC2, hC', hp]
  funext q
  rcases q with ⟨u, v, w⟩ | q | ⟨v, w⟩ | q | q
  · simpa only [aeval_frame_inl, parB] using he (.inl (u, v, w))
  · have := congrFun (congrFun hp q.1.1) q.1.2
    simpa only [parP, dite_eq_left q.2] using this
  · exact congrFun (congrFun eg v) w
  · have := congrFun (congrFun ek q.1.1) q.1.2
    simpa only [parK, Matrix.of_apply, dite_eq_left q.2] using this
  · rw [hz, hz']

end Threshold
