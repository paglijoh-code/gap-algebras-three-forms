import Threshold.Bridge
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The explicit map of the transfer theorem and its marked point. The five statements at the
end are the whole of Section 2 after the block lemma. Nothing here is claimed as proved. -/

open MvPolynomial

namespace Threshold

variable {n r : ℕ}

/-- Two rows in which `P i`, `P j` have a nonzero minor, for `i ≠ j`. -/
def IsRows (P : Fin n → Fin r → ℚ) (π : Fin n → Fin n → Fin r × Fin r) : Prop :=
  ∀ i j, i ≠ j → P i (π i j).1 * P j (π i j).2 - P i (π i j).2 * P j (π i j).1 ≠ 0

/-- The nonzero relation marked on each collinear triple: `∑ L j k i • P i = 0` over the cyclic
rotations of `(i, j, k)`. -/
structure IsRel (P : Fin n → Fin r → ℚ) (L : Fin n → Fin n → Fin n → ℚ) : Prop where
  alt : ∀ i j k, L i j k = -L j i k
  supp : ∀ i j k, L i j k ≠ 0 ↔ Collinear3 P i j k
  rel : ∀ i j k ν, L j k i * P i ν + L k i j * P j ν + L i j k * P k ν = 0

/-- Coordinates `(v, w, ν)` of the second bracket that stay transverse. In a diagonal block the
row `t i` and the matrix entry `(0, 0)` are removed, in block `(j, i)` the two rows `π j i`. -/
def Slice (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r) (q : Ix n × Ix n × Fin r) :
    Prop :=
  if q.1.1 = q.2.1.1 then q.2.2 ≠ t q.1.1 ∧ ¬(q.1.2.val = 0 ∧ q.2.1.2.val = 0)
  else q.2.2 ≠ (π q.1.1 q.2.1.1).1 ∧ q.2.2 ≠ (π q.1.1 q.2.1.1).2

instance (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r) : DecidablePred (Slice t π) :=
  fun q ↦ by unfold Slice; infer_instance

/-- Parameters: the first bracket, the points, the frame `g` of `V`, the frame `k` of `W` with
identity diagonal blocks, and the transverse coordinates `z`. -/
abbrev Par (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r) :=
  (Ix n × Ix n × Ix n) ⊕ {q : Fin n × Fin r // q.2 ≠ t q.1} ⊕ (Ix n × Ix n) ⊕
    {q : Ix n × Ix n // q.1.1 ≠ q.2.1} ⊕ {q // Slice t π q}

section
variable {A : Type} [CommRing A] (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r)
  (y : Par t π → A)

/-- The pieces of a parameter with values in any ring. -/
def parB (u v w : Ix n) : A := y (.inl (u, v, w))
def parP (i : Fin n) (ν : Fin r) : A := if h : ν ≠ t i then y (.inr (.inl ⟨(i, ν), h⟩)) else 1
def parG : Matrix (Ix n) (Ix n) A := Matrix.of fun v w ↦ y (.inr (.inr (.inl (v, w))))
def parK : Matrix (Ix n) (Ix n) A := Matrix.of fun v w ↦
  if h : v.1 ≠ w.1 then y (.inr (.inr (.inr (.inl ⟨(v, w), h⟩)))) else if v = w then 1 else 0
def parZ (ν : Fin r) : Matrix (Ix n) (Ix n) A := Matrix.of fun v w ↦
  if h : Slice t π (v, w, ν) then y (.inr (.inr (.inr (.inr ⟨(v, w, ν), h⟩)))) else 0

/-- The second bracket in slice form: `p_i ⊗ 1` on the diagonal blocks, plus `z`. -/
def sliceC (ν : Fin r) : Matrix (Ix n) (Ix n) A :=
  Matrix.diagonal (fun v ↦ parP t π y v.1 ν) + parZ t π y ν

/-- The second bracket after changing frames. -/
def frameC (ν : Fin r) : Matrix (Ix n) (Ix n) A :=
  parG t π y * sliceC t π y ν * parK t π y

end

/-- The map from parameters to pairs of brackets. The first bracket is a free coordinate. -/
noncomputable def frame (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r) :
    Coord (Ix n) (Ix n) (Fin r) → MvPolynomial (Par t π) ℚ
  | .inl q => X (.inl q)
  | .inr (v, w, ν) => frameC t π X ν v w

/-- The marked first bracket. -/
def markB (b : ∀ i : Fin n, Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) →
    Fin (9 * (i.val + 1)) → ℚ) (L : Fin n → Fin n → Fin n → ℚ) (u v w : Ix n) : ℚ :=
  (if h : u.1 = w.1 ∧ v.1 = w.1 then
    b w.1 w.2 (Fin.cast (by rw [h.1]) u.2) (Fin.cast (by rw [h.2]) v.2) else 0) +
  if u.2.val = 0 ∧ v.2.val = 0 ∧ w.2.val = 0 then L u.1 v.1 w.1 else 0

/-- The marked parameter: `p = P`, `g = k = 1`, `z = 0`. -/
def mark (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r)
    (b : ∀ i : Fin n, Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) →
      Fin (9 * (i.val + 1)) → ℚ) (L : Fin n → Fin n → Fin n → ℚ) : Par t π → ℚ
  | .inl q => markB b L q.1 q.2.1 q.2.2
  | .inr (.inl q) => P q.1.1 q.1.2
  | .inr (.inr (.inl q)) => if q.1 = q.2 then 1 else 0
  | .inr (.inr (.inr _)) => 0

/-- Everything that is chosen once and for all. -/
structure Setup (P : Fin n → Fin r → ℚ) (t : Fin n → Fin r) (π : Fin n → Fin n → Fin r × Fin r)
    (b : ∀ i : Fin n, Fin (9 * (i.val + 1)) → Fin (9 * (i.val + 1)) →
      Fin (9 * (i.val + 1)) → ℚ) (L : Fin n → Fin n → Fin n → ℚ) : Prop where
  config : IsConfig P t
  rows : IsRows P π
  block : ∀ i, IsBlock (b i)
  rel : IsRel P L

/-- The choices can be made. -/
def SetupExists : Prop :=
  ∀ {n r : ℕ} {P : Fin n → Fin r → ℚ} {t : Fin n → Fin r}, IsConfig P t →
    ∃ π b L, Setup P t π b L

/-- Both marked brackets are onto. The second one at the mark is `p_i ⊗ 1` on block `(i, i)`. -/
def MarkOnto : Prop :=
  ∀ {n r : ℕ} {P : Fin n → Fin r → ℚ} {t π b L}, Setup P t π b L →
    Submodule.span ℚ (Set.range fun p : Ix n × Ix n ↦ fun w ↦
      eval (mark P t π b L) (frame t π (.inl (p.1, p.2, w)))) = ⊤ ∧
    Submodule.span ℚ (Set.range fun p : Ix n × Ix n ↦ fun ν ↦
      eval (mark P t π b L) (frame t π (.inr (p.1, p.2, ν)))) = ⊤

/-- Lemma 2.4: the frame map has bijective derivative at the mark. -/
def FrameDeriv : Prop :=
  ∀ {n r : ℕ} {P : Fin n → Fin r → ℚ} {t π b L}, Setup P t π b L →
    Function.Bijective (deriv (frame t π) (mark P t π b L))

/-- Lemma 2.5: near the mark the transverse coordinates vanish on every solution, in every
ring. Used for `Residual` and `FrameInj`. -/
def KillZ : Prop :=
  ∀ {n r : ℕ} {P : Fin n → Fin r → ℚ} {t π b L}, Setup P t π b L →
    ∃ δ : MvPolynomial (Par t π) ℚ, eval (mark P t π b L) δ ≠ 0 ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : Par t π → A),
        Sol (pull (frame t π) (lawEqs ℚ (Ix n) (Ix n) (Fin r))) A y → IsUnit (aeval y δ) →
        ∀ q, y (.inr (.inr (.inr (.inr q)))) = 0

/-- Lemma 2.6: near the mark the pulled back law equations define the collinearity
scheme times an affine space. -/
def Residual : Prop :=
  ∀ {n r : ℕ} {P : Fin n → Fin r → ℚ} {t π b L}, Setup P t π b L →
    ∃ (s : ℕ) (h : Sol (collEqs P t) ℚ fun q ↦ P q.1 q.2)
      (h' : Sol (pull (frame t π) (lawEqs ℚ (Ix n) (Ix n) (Fin r))) ℚ (mark P t π b L)),
      LocIso (zeroSec h.hom s) h'.hom

/-- The last part of Section 2: near the mark the frame map is injective on solutions in
every field. -/
def FrameInj : Prop :=
  ∀ {n r : ℕ} {P : Fin n → Fin r → ℚ} {t π b L}, Setup P t π b L →
    ∃ δ : MvPolynomial (Par t π) ℚ, eval (mark P t π b L) δ ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (y y' : Par t π → K),
        Sol (lawEqs ℚ (Ix n) (Ix n) (Fin r)) K (fun i ↦ aeval y (frame t π i)) →
        aeval y δ ≠ 0 → aeval y' δ ≠ 0 →
        (∀ i, aeval y (frame t π i) = aeval y' (frame t π i)) → y = y'

end Threshold
