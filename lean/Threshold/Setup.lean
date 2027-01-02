import Threshold.Statement
import Threshold.Indep
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Section 2, setup: the rows, blocks and marked relations can be chosen, and both marked
brackets are onto. -/

open MvPolynomial

namespace Threshold

variable {n r : ℕ}

private theorem rows_exist {P : Fin n → Fin r → ℚ} {t : Fin n → Fin r} (hP : IsConfig P t) :
    ∃ π, IsRows P π := by
  have key : ∀ i j, ∃ p : Fin r × Fin r, i ≠ j → P i p.1 * P j p.2 - P i p.2 * P j p.1 ≠ 0 := by
    intro i j
    by_cases hij : i = j
    · exact ⟨(t i, t i), fun h ↦ (h hij).elim⟩
    by_contra hc
    push Not at hc
    have dep : P j (t i) • P i + (-1 : ℚ) • P j = 0 := by
      ext ν
      have h := (hc (t i, ν)).2
      simp only [hP.norm, one_mul] at h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h
    have := (LinearIndependent.pair_iff.mp (hP.pair i j hij) _ _ dep).2
    norm_num at this
  choose π hπ using key
  exact ⟨π, hπ⟩

/-- Two linear functionals, given by coefficients, which separate every pair of points. -/
private theorem plane_exists {P : Fin n → Fin r → ℚ} {t : Fin n → Fin r} (hP : IsConfig P t) :
    ∃ c : Fin 2 × Fin r → ℚ, ∀ i j, i ≠ j →
      (∑ ν, c (0, ν) * P i ν) * (∑ ν, c (1, ν) * P j ν) -
        (∑ ν, c (1, ν) * P i ν) * (∑ ν, c (0, ν) * P j ν) ≠ 0 := by
  obtain ⟨π, hπ⟩ := rows_exist hP
  let F : Fin 2 → Fin n → MvPolynomial (Fin 2 × Fin r) ℚ := fun k i ↦ ∑ ν, X (k, ν) * C (P i ν)
  let Q : Fin n × Fin n → MvPolynomial (Fin 2 × Fin r) ℚ := fun p ↦
    F 0 p.1 * F 1 p.2 - F 1 p.1 * F 0 p.2
  have hQ : ∀ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), Q p ≠ 0 := by
    intro p hp h0
    have hp' := (Finset.mem_filter.mp hp).2
    apply hπ p.1 p.2 hp'
    have := congrArg (eval fun q : Fin 2 × Fin r ↦
      if q.2 = (if q.1 = 0 then (π p.1 p.2).1 else (π p.1 p.2).2) then (1 : ℚ) else 0) h0
    simpa [Q, F, mul_comm] using this
  have hprod := Finset.prod_ne_zero_iff.mpr hQ
  have : ∃ c, eval c (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), Q p) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hprod (MvPolynomial.funext fun c ↦ by rw [hc c, map_zero])
  obtain ⟨c, hc⟩ := this
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  refine ⟨c, fun i j hij ↦ ?_⟩
  simpa [Q, F] using hc (i, j) (by simpa using hij)

private theorem indep_perm (P : Fin n → Fin r → ℚ) (i j k : Fin n) (σ : Equiv.Perm (Fin 3))
    {i' j' k' : Fin n} (h : ![P i, P j, P k] ∘ σ = ![P i', P j', P k']) :
    LinearIndependent ℚ ![P i', P j', P k'] ↔ LinearIndependent ℚ ![P i, P j, P k] := by
  rw [← h]
  exact linearIndependent_equiv σ

private theorem collinear_swap (P : Fin n → Fin r → ℚ) (i j k : Fin n) :
    Collinear3 P i j k ↔ Collinear3 P j i k := by
  have h := indep_perm P i j k (Equiv.swap 0 1) (i' := j) (j' := i) (k' := k)
    (by ext x : 1; fin_cases x <;> rfl)
  unfold Collinear3
  rw [h, ne_comm (a := j) (b := i)]
  tauto

private theorem collinear_rot (P : Fin n → Fin r → ℚ) (i j k : Fin n) :
    Collinear3 P i j k ↔ Collinear3 P j k i := by
  have h := indep_perm P i j k (finRotate 3) (i' := j) (j' := k) (k' := i)
    (by ext x : 1; fin_cases x <;> rfl)
  unfold Collinear3
  rw [h, ne_comm (a := k) (b := i), ne_comm (a := j) (b := i)]
  tauto

private theorem rel_exists {P : Fin n → Fin r → ℚ} {t : Fin n → Fin r} (hP : IsConfig P t) :
    ∃ L, IsRel P L := by
  classical
  obtain ⟨c, hc⟩ := plane_exists hP
  let f : Fin 2 → Fin n → ℚ := fun k i ↦ ∑ ν, c (k, ν) * P i ν
  let D : Fin n → Fin n → ℚ := fun i j ↦ f 0 i * f 1 j - f 1 i * f 0 j
  refine ⟨fun i j k ↦ if Collinear3 P i j k then D i j else 0, ?_, ?_, ?_⟩
  · intro i j k
    simp only [collinear_swap P j i k]
    split_ifs
    · simp only [D]; ring
    · simp
  · intro i j k
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra hn
      exact h (ite_eq_right hn)
    · simp only [ite_eq_left h]
      exact hc i j h.1
  · intro i j k ν
    simp only [← collinear_rot P i j k, collinear_rot P k i j]
    split_ifs with h
    swap
    · simp
    have hk : P k ∈ Submodule.span ℚ (Set.range ![P i, P j]) := by
      by_contra hk
      refine h.2.2.2 ?_
      have e : Fin.snoc ![P i, P j] (P k) = ![P i, P j, P k] := by
        ext x : 1; fin_cases x <;> rfl
      rw [← e]
      exact linearIndependent_finSnoc.mpr ⟨hP.pair i j h.1, hk⟩
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hk
    obtain ⟨α, β, hk⟩ := hk
    have hν : ∀ μ, P k μ = α * P i μ + β * P j μ := fun μ ↦ by simp [← hk]
    have hf : ∀ l, f l k = α * f l i + β * f l j := fun l ↦ by
      simp only [f, hν, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    simp only [D, hf, hν ν]
    ring

theorem setupExists (h : BlockLemma) : SetupExists := by
  intro n r P t hP
  obtain ⟨π, hπ⟩ := rows_exist hP
  choose b hb using h
  obtain ⟨L, hL⟩ := rel_exists hP
  exact ⟨π, fun i ↦ b i.val, L, hP, hπ, fun i ↦ hb i.val, hL⟩

/-- A family spans if only the zero functional kills it. -/
private theorem span_top_of_dual {ι κ : Type*} [Fintype ι] [DecidableEq ι] (v : κ → ι → ℚ)
    (h : ∀ y : ι → ℚ, (∀ p, ∑ i, y i * v p i = 0) → y = 0) :
    Submodule.span ℚ (Set.range v) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  have e : ∀ x, f x = ∑ i, f (fun j ↦ if i = j then 1 else 0) * x i := fun x ↦ by
    simp only [LinearMap.pi_apply_eq_sum_univ f x, smul_eq_mul, mul_comm]
  have y0 := h (fun i ↦ f fun j ↦ if i = j then 1 else 0) fun p ↦ by
    rw [← e]
    exact hle (Submodule.subset_span ⟨p, rfl⟩)
  refine hf (LinearMap.ext fun x ↦ ?_)
  rw [e]
  simp [congrFun y0]

private theorem markB_onto {P : Fin n → Fin r → ℚ} {t π b L} (S : Setup P t π b L) :
    Submodule.span ℚ (Set.range fun p : Ix n × Ix n ↦ fun w ↦ markB b L p.1 p.2 w) = ⊤ := by
  refine span_top_of_dual _ fun y hy ↦ ?_
  have block : ∀ i, (fun c ↦ y ⟨i, c⟩) = 0 := by
    intro i
    have : Nontrivial (Fin (9 * (i.val + 1))) := Fin.nontrivial_iff_two_le.mpr (by omega)
    refine (S.block i).indep _ fun a a' ↦ ?_
    have L0 : ∀ k, L i i k = 0 := fun k ↦ by
      by_contra h
      exact ((S.rel.supp i i k).mp h).1 rfl
    have := hy (⟨i, a⟩, ⟨i, a'⟩)
    rw [Fintype.sum_sigma, Finset.sum_eq_single i] at this
    · simpa [markB, L0] using this
    · intro k _ hk
      simp [markB, L0, Ne.symm hk]
    · simp
  ext ⟨i, c⟩
  exact congrFun (block i) c

private theorem eval_frameC (P : Fin n → Fin r → ℚ) {t : Fin n → Fin r} (hP : ∀ i, P i (t i) = 1)
    (π b L) (ν : Fin r) (v w : Ix n) :
    eval (mark P t π b L) (frameC t π X ν v w) = if v = w then P v.1 ν else 0 := by
  set m := mark P t π b L with hm
  have hG : (eval m).mapMatrix (parG t π X) = 1 := by
    ext v w
    simp [parG, hm, mark, Matrix.one_apply]
  have hK : (eval m).mapMatrix (parK t π X) = 1 := by
    ext v w
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, parK, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · exact (h1 (h2 ▸ rfl)).elim
    · simp [hm, mark]
    · simp
    · simp
  have hp : ∀ i, eval m (parP t π X i ν) = P i ν := fun i ↦ by
    unfold parP
    split_ifs with h
    · simp [hm, mark]
    · rw [not_not.mp h, hP, map_one]
  have hC : (eval m).mapMatrix (sliceC t π X ν) = Matrix.diagonal fun v ↦ P v.1 ν := by
    have hZ : (eval m).mapMatrix (parZ t π X ν) = 0 := by
      ext v w
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, parZ, Matrix.of_apply,
        Matrix.zero_apply]
      split_ifs
      · simp [hm, mark]
      · simp
    rw [sliceC, map_add, hZ, add_zero, RingHom.mapMatrix_apply,
      Matrix.diagonal_map (map_zero _)]
    simp only [hp]
  have : (eval m).mapMatrix (frameC t π X ν) = Matrix.diagonal fun v ↦ P v.1 ν := by
    rw [frameC, map_mul, map_mul, hG, hK, hC, one_mul, mul_one]
  exact congrFun (congrFun this v) w

theorem markOnto : MarkOnto := by
  intro n r P t π b L S
  refine ⟨?_, ?_⟩
  · simpa only [frame, eval_X, mark] using markB_onto S
  · refine top_le_iff.mp (S.config.span ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    have z : 0 < 9 * (i.val + 1) := by omega
    refine ⟨(⟨i, 0, z⟩, ⟨i, 0, z⟩), funext fun ν ↦ ?_⟩
    simp [frame, eval_frameC P S.config.norm]

end Threshold
