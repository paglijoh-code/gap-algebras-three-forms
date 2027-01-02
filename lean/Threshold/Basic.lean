import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Definitions for the threshold theorem. -/

open MvPolynomial

namespace Threshold

/-! ### Systems of equations over `ℚ` and their solutions -/

/-- The coordinate ring of a system of equations. -/
abbrev Sys {σ : Type} (E : Set (MvPolynomial σ ℚ)) := MvPolynomial σ ℚ ⧸ Ideal.span E

section
variable {σ : Type} {E : Set (MvPolynomial σ ℚ)}

/-- Solutions with values in `A`. -/
def Sol (E : Set (MvPolynomial σ ℚ)) (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A) : Prop :=
  ∀ f ∈ E, aeval x f = 0

/-- The homomorphism of a solution. -/
noncomputable def Sol.hom {A : Type} [CommRing A] [Algebra ℚ A] {x : σ → A} (h : Sol E A x) :
    Sys E →ₐ[ℚ] A :=
  Ideal.Quotient.liftₐ _ (aeval x) fun _ hf ↦
    (Ideal.span_le (I := RingHom.ker (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] A))).mpr h hf

@[simp] theorem Sol.hom_mk {A : Type} [CommRing A] [Algebra ℚ A] {x : σ → A} (h : Sol E A x)
    (f : MvPolynomial σ ℚ) : h.hom (Ideal.Quotient.mk _ f) = aeval x f := rfl

/-- The solution of a homomorphism. -/
theorem sol_of_hom {A : Type} [CommRing A] [Algebra ℚ A] (φ : Sys E →ₐ[ℚ] A) :
    Sol E A fun i ↦ φ (Ideal.Quotient.mk _ (X i)) := by
  intro f hf
  have : aeval (fun i ↦ φ (Ideal.Quotient.mk _ (X i))) =
      φ.comp (Ideal.Quotient.mkₐ ℚ (Ideal.span E)) := by
    ext i; simp
  rw [this]
  change φ (Ideal.Quotient.mk _ f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf), map_zero]

theorem sys_hom_ext {A : Type} [CommRing A] [Algebra ℚ A] {φ ψ : Sys E →ₐ[ℚ] A}
    (h : ∀ i, φ (Ideal.Quotient.mk _ (X i)) = ψ (Ideal.Quotient.mk _ (X i))) : φ = ψ := by
  refine Ideal.Quotient.algHom_ext _ ?_
  ext i; exact h i
end

/-! ### Laws -/

section Law

variable (k : Type*) [CommRing k] (V W Z : Type*) [Fintype W]

/-- Coordinates of a pair of brackets `B : V × V → W`, `C : V × W → Z`. -/
abbrev Coord := (V × V × W) ⊕ (V × W × Z)

/-- The cyclic sum `C(u, B(v,t)) + C(v, B(t,u)) + C(t, B(u,v))`, coordinate `z`. -/
def cyc {A : Type*} [CommRing A] {V W Z : Type*} [Fintype W]
    (b : V → V → W → A) (c : V → W → Z → A) (u v t : V) (z : Z) : A :=
  ∑ w, (b v t w * c u w z + b t u w * c v w z + b u v w * c t w z)

/-- The generic brackets. -/
noncomputable def genB (i j : V) (w : W) : MvPolynomial (Coord V W Z) k := X (.inl (i, j, w))
noncomputable def genC (i : V) (w : W) (z : Z) : MvPolynomial (Coord V W Z) k := X (.inr (i, w, z))

/-- All equations: `B` is alternating and the Jacobi identity holds. No radical is taken. -/
def lawEqs : Set (MvPolynomial (Coord V W Z) k) :=
  {f | ∃ i w, f = genB k V W Z i i w} ∪
  {f | ∃ i j w, f = genB k V W Z i j w + genB k V W Z j i w} ∪
  {f | ∃ u v t z, f = cyc (genB k V W Z) (genC k V W Z) u v t z}

/-- The coordinate ring of all pairs of brackets satisfying Jacobi, before surjectivity. -/
abbrev LawRing := MvPolynomial (Coord V W Z) k ⧸ Ideal.span (lawEqs k V W Z)

variable {k V W Z}

/-- The brackets of a point of the law scheme with values in `A`. -/
noncomputable def brB {A : Type*} [CommRing A] (φ : LawRing k V W Z →+* A) (i j : V) (w : W) : A :=
  φ (Ideal.Quotient.mk _ (genB k V W Z i j w))
noncomputable def brC {A : Type*} [CommRing A] (φ : LawRing k V W Z →+* A) (i : V) (w : W) (z : Z) :
    A :=
  φ (Ideal.Quotient.mk _ (genC k V W Z i w z))

/-- Both brackets are onto: the law is generated in degree one. -/
def Onto {K : Type*} [Field K] (φ : LawRing k V W Z →+* K) : Prop :=
  Submodule.span K (Set.range fun p : V × V ↦ brB φ p.1 p.2) = ⊤ ∧
  Submodule.span K (Set.range fun p : V × W ↦ brC φ p.1 p.2) = ⊤

end Law

/-! ### Pointed local isomorphism -/

/-- Basic open neighborhoods of the rational points `a` and `b` are isomorphic over `ℚ`, and the
isomorphism matches the points. The map `q` is the common point of the two neighborhoods. -/
def LocIso {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (a : A →ₐ[ℚ] ℚ) (b : B →ₐ[ℚ] ℚ) : Prop :=
  ∃ (g : A) (f : B) (e : Localization.Away g ≃ₐ[ℚ] Localization.Away f)
    (q : Localization.Away g →ₐ[ℚ] ℚ),
    (∀ x, q (algebraMap A _ x) = a x) ∧ ∀ y, q (e.symm (algebraMap B _ y)) = b y

/-- The point `(a, 0)` of `Spec A × 𝔸ˢ`. -/
noncomputable def zeroSec {A : Type*} [CommRing A] [Algebra ℚ A] (a : A →ₐ[ℚ] ℚ) (s : ℕ) :
    MvPolynomial (Fin s) A →ₐ[ℚ] ℚ :=
  a.comp ((aeval (0 : Fin s → A)).restrictScalars ℚ)

/-! ### Collinearity schemes -/

section Coll

variable {n r : ℕ}

/-- Points `i, j, k` are distinct labels and collinear at the configuration `P`. -/
def Collinear3 (P : Fin n → Fin r → ℚ) (i j k : Fin n) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ LinearIndependent ℚ ![P i, P j, P k]

/-- Normalization `p i (t i) = 1` and all `3 × 3` minors of every collinear triple of `P`. -/
def collEqs (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r) : Set (MvPolynomial (Fin n × Fin r) ℚ) :=
  {f | ∃ i, f = X (i, t i) - 1} ∪
  {f | ∃ i j k, Collinear3 P i j k ∧ ∃ ν : Fin 3 → Fin r,
    f = Matrix.det (Matrix.of fun x y : Fin 3 ↦ (X (![i, j, k] x, ν y) :
      MvPolynomial (Fin n × Fin r) ℚ))}

abbrev CollRing (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r) := Sys (collEqs P t)

/-- Distinct points spanning the projective space, in normalized lifts. -/
structure IsConfig (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r) : Prop where
  norm : ∀ i, P i (t i) = 1
  pair : ∀ i j, i ≠ j → LinearIndependent ℚ ![P i, P j]
  span : Submodule.span ℚ (Set.range P) = ⊤

end Coll

/-! ### Blocks -/

/-- `b a` is the bivector `b_a` of the block lemma, as an alternating matrix. The identity solves
`∑ X e_a ∧ b_a = 0`, and only its multiples do. -/
structure IsBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ι → ι → ℚ) : Prop where
  diag : ∀ a i, b a i i = 0
  alt : ∀ a i j, b a i j = -b a j i
  one : ∀ i j k, b i j k + b j k i + b k i j = 0
  ker : ∀ x : ι → ι → ℚ,
    (∀ i j k, ∑ a, (x i a * b a j k + x j a * b a k i + x k a * b a i j) = 0) →
    ∃ c : ℚ, ∀ i a, x i a = if i = a then c else 0

/-- Basis of `V` and of `W`. The point with label `i` gets a block of size `9 (i + 1)`. The sizes
are distinct, so the law remembers the labels. -/
abbrev Ix (n : ℕ) := Σ i : Fin n, Fin (9 * (i.val + 1))

/-! ### Scalar systems -/

/-- `M` additions and multiplications on `N + 2` labels. Labels `0` and `1` carry the constants.
`op m = (true, a, b, c)` is `a + b = c` and `(false, a, b, c)` is `a * b = c`. -/
structure Ops (N M : ℕ) where
  op : Fin M → Bool × Fin (N + 2) × Fin (N + 2) × Fin (N + 2)

/-- The polynomial of one operation. -/
noncomputable def opPoly {N : ℕ} (o : Bool × Fin (N + 2) × Fin (N + 2) × Fin (N + 2)) :
    MvPolynomial (Fin (N + 2)) ℚ :=
  (if o.1 then X o.2.1 + X o.2.2.1 else X o.2.1 * X o.2.2.1) - X o.2.2.2

noncomputable def opEqs {N M : ℕ} (S : Ops N M) : Set (MvPolynomial (Fin (N + 2)) ℚ) :=
  {X 0, X 1 - 1} ∪ Set.range fun m ↦ opPoly (S.op m)

/-- Distinct labels have distinct values, nothing is added to `0`, and nothing is multiplied
by `0` or `1`. -/
structure Separated {N M : ℕ} (S : Ops N M) (v : Fin (N + 2) → ℚ) : Prop where
  sol : Sol (opEqs S) ℚ v
  inj : Function.Injective v
  add : ∀ m, (S.op m).1 = true → (S.op m).2.1 ≠ 0 ∧ (S.op m).2.2.1 ≠ 0
  mul : ∀ m, (S.op m).1 = false → (S.op m).2.1 ≠ 0 ∧ (S.op m).2.2.1 ≠ 0 ∧
    (S.op m).2.1 ≠ 1 ∧ (S.op m).2.2.1 ≠ 1

end Threshold
