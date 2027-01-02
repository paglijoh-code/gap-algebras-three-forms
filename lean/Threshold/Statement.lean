import Threshold.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Relation

/-! The statements to prove, as propositions. Nothing here is claimed: a statement counts as
proved only when a theorem of that type is checked in `Axioms`. -/

open MvPolynomial AlgebraicGeometry CategoryTheory

namespace Threshold

/-! ### Three or more outputs -/

/-- Theorem 1.1 (ii): every pointed affine `ℚ`-scheme of finite type, times an affine space, is
locally isomorphic over `ℚ` to a law scheme with `dim V = dim W`. -/
def OpenRealization (r : ℕ) : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)) (p : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℚ),
    ∃ (d s : ℕ) (l : LawRing ℚ (Fin d) (Fin d) (Fin r) →ₐ[ℚ] ℚ),
      0 < d ∧ Onto l.toRingHom ∧ LocIso (zeroSec p s) l

/-- The block lemma, Lemma 2.3, for every size `9 (k + 1)`. The paper needs size 9 only. -/
def BlockLemma : Prop :=
  ∀ k : ℕ, ∃ b : Fin (9 * (k + 1)) → Fin (9 * (k + 1)) → Fin (9 * (k + 1)) → ℚ, IsBlock b

/-- The transfer theorem. It is Theorem 2.2 with blocks of distinct sizes in place of the
hypothesis that the collinear triples have no symmetry. -/
def Transfer (r : ℕ) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r), IsConfig P t →
    ∃ (L : ℕ) (h : Sol (collEqs P t) ℚ fun q ↦ P q.1 q.2)
      (l : LawRing ℚ (Ix n) (Ix n) (Fin r) →ₐ[ℚ] ℚ),
      Onto l.toRingHom ∧ LocIso (zeroSec h.hom L) l

/-- Section 3.1: every pointed system is, up to free coordinates, a separated scalar system. At
least `k` operations are used. -/
def Presentation : Prop :=
  ∀ (k n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)) (p : (MvPolynomial (Fin n) ℚ ⧸ I) →ₐ[ℚ] ℚ),
    ∃ (N M m : ℕ) (S : Ops N M) (v : Fin (N + 2) → ℚ) (h : Separated S v),
      k ≤ M ∧ LocIso (zeroSec p m) h.sol.hom

/-- Sections 3.2 to 3.4: a separated scalar system is a collinearity scheme. There are no spare
points, so `M + 2` must be at least `r`. -/
def Geometry (r : ℕ) : Prop :=
  ∀ (N M : ℕ) (S : Ops N M) (v : Fin (N + 2) → ℚ) (h : Separated S v), 0 < M → r ≤ M + 2 →
    ∃ (n m : ℕ) (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r)
      (h' : Sol (collEqs P t) ℚ fun q ↦ P q.1 q.2),
      0 < n ∧ IsConfig P t ∧ LocIso (zeroSec h.sol.hom m) h'.hom

/-! ### The full theorem -/

/-- A finite type `K`-scheme with a point, closed or not. -/
structure Pointed (K : Type) [Field K] where
  X : Over (Spec (.of K))
  ft : LocallyOfFiniteType X.hom
  qc : QuasiCompact X.hom
  pt : X.left

/-- Joined by a finite zigzag of pointed smooth morphisms over `K`. -/
def SmoothEquiv {K : Type} [Field K] : Pointed K → Pointed K → Prop :=
  Relation.EqvGen fun P Q ↦ ∃ f : P.X ⟶ Q.X, Smooth f.left ∧ f.left P.pt = Q.pt

/-- `Spec A` with a marked prime. -/
noncomputable def Pointed.spec {K : Type} [Field K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (x : PrimeSpectrum A) : Pointed K where
  X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))
  ft := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact (RingHom.finiteType_algebraMap).mpr inferInstance
  qc := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    infer_instance
  pt := x

/-- The complex point with the coordinates `a` of a rational zero of `I`. -/
noncomputable def complexPoint {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ)) (a : Fin n → ℚ)
    (h : ∀ f ∈ I, eval a f = 0) :
    (MvPolynomial (Fin n) ℂ ⧸ I.map (MvPolynomial.map (algebraMap ℚ ℂ))) →+* ℂ :=
  Ideal.Quotient.lift _ (eval fun i ↦ (a i : ℂ)) (by
    have : I.map (MvPolynomial.map (algebraMap ℚ ℂ)) ≤
        RingHom.ker (eval fun i ↦ (a i : ℂ)) := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      have e : eval (fun i ↦ (a i : ℂ)) (MvPolynomial.map (algebraMap ℚ ℂ) f) =
          algebraMap ℚ ℂ (eval a f) := by
        rw [eval_map, ← eval₂_id, ← coe_eval₂Hom, ← coe_eval₂Hom, ← RingHom.comp_apply]
        congr 1
        ext i <;> simp
      simp [RingHom.mem_ker, e, h f hf]
    exact fun f hf ↦ this hf)

/-- Theorem 1.1 (iii). The law is marked at any point over which both brackets are onto. -/
def SmoothRealization (r : ℕ) : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℚ)) (a : Fin n → ℚ) (h : ∀ f ∈ I, eval a f = 0),
    ∃ (d w : ℕ) (x : PrimeSpectrum (LawRing ℂ (Fin d) (Fin w) (Fin r))),
      0 < d ∧ 0 < w ∧
      Onto (algebraMap (LawRing ℂ (Fin d) (Fin w) (Fin r)) x.asIdeal.ResidueField) ∧
      SmoothEquiv (Pointed.spec (K := ℂ) _
          ⟨RingHom.ker (complexPoint I a h), RingHom.ker_isPrime _⟩)
        (Pointed.spec (K := ℂ) _ x)

/-- Theorem 1.1. -/
def MainTheorem : Prop :=
  ∀ r : ℕ, 0 < r → [3 ≤ r, OpenRealization r, SmoothRealization r].TFAE

end Threshold
