import Threshold.Frame
import Threshold.Statement
import Mathlib.RingTheory.MvPolynomial.Localization

/-! Assembly of (i) ⇒ (ii). The open realization theorem follows from the statements listed in
`openRealization_of`, each of which has its own module. -/

open MvPolynomial

namespace Threshold

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
  {a : A →ₐ[ℚ] ℚ} {b : B →ₐ[ℚ] ℚ}

theorem LocIso.of_equiv (e : A ≃ₐ[ℚ] B) (h : ∀ x, b (e x) = a x) : LocIso a b := by
  refine .of_common { T := B, α := e, β := AlgHom.id ℚ B, g := 1, f := 1, hα := ?_, hβ := ?_
                      q := b, ha := h, hb := fun _ ↦ rfl }
  · exact @IsLocalization.away_of_isUnit_of_bijective _ _ _ _ e.toAlgHom.toRingHom.toAlgebra _
      isUnit_one e.bijective
  · exact IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Adding free coordinates to a localization. -/
theorem IsAway.mv {T : Type} [CommRing T] [Algebra ℚ T] {α : A →ₐ[ℚ] T} {g : A}
    (h : IsAway α g) (s : ℕ) :
    IsAway (MvPolynomial.mapAlgHom (σ := Fin s) α) (C g) := by
  let _ := α.toRingHom.toAlgebra
  have : IsLocalization.Away g T := h
  have h1 := MvPolynomial.isLocalization (σ := Fin s) (Submonoid.powers g) T
  rw [Submonoid.map_powers] at h1
  have h2 : (MvPolynomial.mapAlgHom (σ := Fin s) α).toRingHom.toAlgebra =
      (inferInstance : Algebra (MvPolynomial (Fin s) A) (MvPolynomial (Fin s) T)) := by
    apply Algebra.algebra_ext; intro r; rfl
  unfold IsAway; rw [h2]; exact h1

theorem zeroSec_C (s : ℕ) (x : A) : zeroSec a s (C x) = a x := by simp [zeroSec]
theorem zeroSec_X (s : ℕ) (i : Fin s) : zeroSec a s (X i) = 0 := by simp [zeroSec]

theorem LocIso.zeroSec (h : LocIso a b) (s : ℕ) :
    LocIso (Threshold.zeroSec a s) (Threshold.zeroSec b s) := by
  obtain ⟨h⟩ := h.common
  have key : ∀ {D : Type} [CommRing D] [Algebra ℚ D] (γ : D →ₐ[ℚ] h.T) (d : D →ₐ[ℚ] ℚ),
      (∀ x, h.q (γ x) = d x) → ∀ x : MvPolynomial (Fin s) D,
        Threshold.zeroSec h.q s (MvPolynomial.mapAlgHom γ x) = Threshold.zeroSec d s x := by
    intro D _ _ γ d hd x
    induction x using MvPolynomial.induction_on with
    | C x => simp [zeroSec_C, hd]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp [zeroSec_X]
  exact .of_common { T := MvPolynomial (Fin s) h.T, α := MvPolynomial.mapAlgHom h.α
                     β := MvPolynomial.mapAlgHom h.β, g := C h.g, f := C h.f
                     hα := IsAway.mv h.hα s, hβ := IsAway.mv h.hβ s
                     q := Threshold.zeroSec h.q s, ha := key _ _ h.ha, hb := key _ _ h.hb }

theorem zeroSec_zeroSec (a : A →ₐ[ℚ] ℚ) (s m : ℕ) :
    LocIso (zeroSec a (s + m)) (zeroSec (zeroSec a m) s) := by
  let e : MvPolynomial (Fin (s + m)) A ≃ₐ[ℚ] MvPolynomial (Fin s) (MvPolynomial (Fin m) A) :=
    ((renameEquiv A finSumFinEquiv.symm).trans (sumAlgEquiv A (Fin s) (Fin m))).restrictScalars ℚ
  refine .of_equiv e fun x ↦ ?_
  induction x using MvPolynomial.induction_on with
  | C x => simp [e, zeroSec_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, zeroSec_X]
    refine congrArg _ ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [e, zeroSec_C, zeroSec_X]

end

theorem transfer_of (hS : SetupExists) (hO : MarkOnto) (hD : FrameDeriv) (hR : Residual)
    (hI : FrameInj) (r : ℕ) : Transfer r := by
  intro n P t hP
  obtain ⟨π, b, L, S⟩ := hS hP
  obtain ⟨s, h, h', iso⟩ := hR S
  obtain ⟨δ, h0, inj⟩ := hI S
  have hl : Sol (lawEqs ℚ (Ix n) (Ix n) (Fin r)) ℚ
      fun i ↦ eval (mark P t π b L) (frame t π i) := by
    intro f hf
    have h1 := h' _ ⟨f, hf, rfl⟩
    have h2 : aeval (fun i ↦ eval (mark P t π b L) (frame t π i)) =
        (aeval (mark P t π b L)).comp (aeval (frame t π)) := by
      ext i; simp
    rw [h2]; exact h1
  refine ⟨s, h, hl.hom, ?_, iso.trans ?_⟩
  · have := hO S
    refine ⟨?_, ?_⟩
    · convert this.1 using 3
      ext p w
      exact aeval_X _ _
    · convert this.2 using 3
      ext p w
      exact aeval_X _ _
  · exact locIso_of_deriv (frame t π) _ _ (hD S) δ h0 inj _ _ (fun i ↦ aeval_X _ i)
      fun i ↦ aeval_X _ i

/-- Renaming the basis vectors of `V = W`. -/
def ren {V V' Z : Type} (e : V ≃ V') : Coord V V Z ≃ Coord V' V' Z where
  toFun := Sum.map (Prod.map e (Prod.map e e)) (Prod.map e (Prod.map e id))
  invFun := Sum.map (Prod.map e.symm (Prod.map e.symm e.symm)) (Prod.map e.symm (Prod.map e.symm id))
  left_inv := by rintro (⟨i, j, w⟩ | ⟨i, w, z⟩) <;> simp
  right_inv := by rintro (⟨i, j, w⟩ | ⟨i, w, z⟩) <;> simp

theorem sol_ren {V V' Z A : Type} [Fintype V] [Fintype V'] [CommRing A] [Algebra ℚ A]
    (e : V ≃ V') {x : Coord V' V' Z → A} (h : Sol (lawEqs ℚ V' V' Z) A x) :
    Sol (lawEqs ℚ V V Z) A (x ∘ ren e) := by
  rw [sol_law_iff] at h ⊢
  refine ⟨fun i w ↦ h.1 _ _, fun i j w ↦ h.2.1 _ _ _, fun u v t z ↦ ?_⟩
  rw [← h.2.2 (e u) (e v) (e t) z]
  exact e.sum_comp fun w ↦ (x (.inl (e v, e t, w)) * x (.inr (e u, w, z)) +
    x (.inl (e t, e u, w)) * x (.inr (e v, w, z)) + x (.inl (e u, e v, w)) * x (.inr (e t, w, z)))

/-- The law scheme does not depend on the names of the basis vectors. -/
noncomputable def renEquiv {V V' Z : Type} [Fintype V] [Fintype V'] (e : V ≃ V') :
    LawRing ℚ V V Z ≃ₐ[ℚ] LawRing ℚ V' V' Z :=
  AlgEquiv.ofAlgHom (sol_ren e (sol_of_hom (AlgHom.id ℚ _))).hom
    (sol_ren e.symm (sol_of_hom (AlgHom.id ℚ _))).hom
    (sys_hom_ext fun i ↦ by
      have : ren e (ren e.symm i) = i := (ren e).apply_symm_apply i
      simp [this])
    (sys_hom_ext fun i ↦ by
      have : ren e.symm (ren e i) = i := (ren e).symm_apply_apply i
      simp [this])

theorem reindex {V : Type} [Fintype V] {d r : ℕ} (e : V ≃ Fin d)
    (l : LawRing ℚ V V (Fin r) →ₐ[ℚ] ℚ) (hl : Onto l.toRingHom) :
    ∃ l' : LawRing ℚ (Fin d) (Fin d) (Fin r) →ₐ[ℚ] ℚ, Onto l'.toRingHom ∧ LocIso l l' := by
  let E := renEquiv (Z := Fin r) e
  have hE : ∀ i, E.symm (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (X (ren e.symm i)) :=
    fun i ↦ aeval_X _ i
  refine ⟨l.comp E.symm, ⟨?_, ?_⟩, .of_equiv E fun x ↦ congrArg l (E.symm_apply_apply x)⟩
  · let f : (V → ℚ) ≃ₗ[ℚ] (Fin d → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
    have h := congrArg (Submodule.map f.toLinearMap) hl.1
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h
    rw [← h, ← (e.prodCongr e).surjective.range_comp]
    congr 2
    ext p w
    exact congrArg l ((hE _).trans (by simp [ren]; rfl))
  · have h := hl.2
    rw [← h, ← (e.prodCongr e).surjective.range_comp]
    congr 2
    ext p w
    exact congrArg l ((hE _).trans (by simp [ren]; rfl))

theorem openRealization_of {r : ℕ} (hr : 3 ≤ r) (hP : Presentation) (hG : Geometry r)
    (hT : Transfer r) : OpenRealization r := by
  intro n I p
  obtain ⟨N, M, m, S, v, h, hM, h1⟩ := hP r n I p
  obtain ⟨n', m', P, t, h', hn, hc, h2⟩ := hG N M S v h (by omega) (by omega)
  obtain ⟨L, h'', l, hl, h3⟩ := hT n' P t hc
  obtain ⟨l', hl', h4⟩ := reindex (Fintype.equivFin (Ix n')) l hl
  have : Nonempty (Ix n') := ⟨⟨⟨0, hn⟩, ⟨0, by omega⟩⟩⟩
  refine ⟨_, L + (m' + m), l', Fintype.card_pos, hl', ?_⟩
  refine (zeroSec_zeroSec p L (m' + m)).trans (.trans (.zeroSec ?_ L) (h3.trans h4))
  exact (zeroSec_zeroSec p m' m).trans ((h1.zeroSec m').trans h2)

end Threshold
