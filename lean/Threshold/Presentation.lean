import Threshold.Statement
import Threshold.Free

/-! Section 3.1: every pointed system is, up to free coordinates, a separated scalar system.
A `State` is a scalar system equivalent to `E` with free coordinates. It grows by a few labels at a
time, each new value being chosen large after all earlier ones. -/

open MvPolynomial Filter

namespace Threshold

namespace Pres

/-! ### Operations over any type of labels -/

abbrev Op (L : Type) := Bool × L × L × L

def mapOp {L L' : Type} (e : L → L') (o : Op L) : Op L' := (o.1, e o.2.1, e o.2.2.1, e o.2.2.2)

def Holds {L A : Type} [Add A] [Mul A] (y : L → A) (o : Op L) : Prop :=
  (if o.1 then y o.2.1 + y o.2.2.1 else y o.2.1 * y o.2.2.1) = y o.2.2.2

def SolOps {L A : Type} [CommRing A] (zero one : L) (ops : List (Op L)) (y : L → A) : Prop :=
  y zero = 0 ∧ y one = 1 ∧ ∀ o ∈ ops, Holds y o

/-- The conditions on operands in `Separated`. -/
def Good {L : Type} (zero one : L) (o : Op L) : Prop :=
  o.2.1 ≠ zero ∧ o.2.2.1 ≠ zero ∧ (o.1 = false → o.2.1 ≠ one ∧ o.2.2.1 ≠ one)

theorem holds_map {L A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (y : L → A) (o : Op L)
    (h : Holds y o) : Holds (φ ∘ y) o := by
  have := congrArg φ h
  rw [apply_ite φ, map_add, map_mul] at this
  exact this

/-! ### States -/

/-- A scalar system whose solutions are those of `E` with free coordinates `ρ`, marked at `a`.
The label `lab i` carries `x i + c i`. -/
structure State {σ : Type} (E : Set (MvPolynomial σ ℚ)) (a : σ → ℚ) (c : σ → ℕ) where
  L : Type
  ρ : Type
  [finL : Fintype L]
  [finρ : Fintype ρ]
  zero : L
  one : L
  lab : σ → L
  ops : List (Op L)
  v : L → ℚ
  pt : ρ → ℚ
  F : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (σ → A) → (ρ → A) → L → A
  G : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (L → A) → σ → A
  H : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (L → A) → ρ → A
  sound : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A) (w : ρ → A), Sol E A x →
    SolOps zero one ops (F A x w)
  back : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : L → A), SolOps zero one ops y →
    Sol E A (G A y) ∧ F A (G A y) (H A y) = y
  left : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A) (w : ρ → A), Sol E A x →
    G A (F A x w) = x ∧ H A (F A x w) = w
  natF : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (x : σ → A) (w : ρ → A), F B (φ ∘ x) (φ ∘ w) = φ ∘ F A x w
  natG : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (y : L → A), G B (φ ∘ y) = φ ∘ G A y
  natH : ∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B)
    (y : L → A), H B (φ ∘ y) = φ ∘ H A y
  value : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A) (w : ρ → A), Sol E A x →
    ∀ i, F A x w (lab i) = x i + (c i : A)
  marked : F ℚ a pt = v
  inj : Function.Injective v
  pos : ∀ l, l ≠ zero → 0 < v l
  big : ∀ i, 2 < v (lab i)
  good : ∀ o ∈ ops, Good zero one o
  root : Sol E ℚ a

attribute [instance] State.finL State.finρ

variable {σ : Type} {E : Set (MvPolynomial σ ℚ)} {a : σ → ℚ} {c : σ → ℕ}

theorem State.solv (s : State E a c) : SolOps s.zero s.one s.ops s.v :=
  s.marked ▸ s.sound ℚ a s.pt s.root

theorem State.ne_zero (s : State E a c) (i : σ) : s.lab i ≠ s.zero := fun h ↦ by
  have := s.big i
  rw [h, s.solv.1] at this
  norm_num at this

theorem State.ne_one (s : State E a c) (i : σ) : s.lab i ≠ s.one := fun h ↦ by
  have := s.big i
  rw [h, s.solv.2.1] at this
  norm_num at this

theorem State.value_sol (s : State E a c) {A : Type} [CommRing A] [Algebra ℚ A] {y : s.L → A}
    (h : SolOps s.zero s.one s.ops y) (i : σ) : y (s.lab i) = s.G A y i + (c i : A) := by
  obtain ⟨h1, h2⟩ := s.back A y h
  have := s.value A (s.G A y) (s.H A y) h1 i
  rwa [h2] at this

/-- `s'` contains `s`. -/
def Ext (s s' : State E a c) : Prop :=
  ∃ e : s.L → s'.L, (∀ i, e (s.lab i) = s'.lab i) ∧ (∀ l, l ≠ s.zero → e l ≠ s'.zero) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : s'.L → A), SolOps s'.zero s'.one s'.ops y →
      SolOps s.zero s.one s.ops (y ∘ e)

theorem Ext.refl (s : State E a c) : Ext s s :=
  ⟨id, fun _ ↦ rfl, fun _ h ↦ h, fun _ _ _ _ h ↦ h⟩

theorem Ext.trans {s s' s'' : State E a c} (h : Ext s s') (h' : Ext s' s'') : Ext s s'' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  exact ⟨e' ∘ e, fun i ↦ by simp [h1, h1'], fun l hl ↦ h2' _ (h2 l hl),
    fun A _ _ y hy ↦ h3 A _ (h3' A y hy)⟩

/-- `P - 2 Q` computes `f` at the values of the variables. -/
def Computes (s : State E a c) (P Q : s.L) (f : MvPolynomial σ ℤ) : Prop :=
  P ≠ s.zero ∧ Q ≠ s.zero ∧ ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : s.L → A),
    SolOps s.zero s.one s.ops y → y P - 2 * y Q = aeval (fun i ↦ y (s.lab i)) f

def Handle (s : State E a c) (f : MvPolynomial σ ℤ) : Prop := ∃ P Q, Computes s P Q f

theorem Computes.ext {s s' : State E a c} {f : MvPolynomial σ ℤ} {P Q : s.L}
    (h : Computes s P Q f) (x : Ext s s') : ∃ P' Q', Computes s' P' Q' f := by
  obtain ⟨e, h1, h2, h3⟩ := x
  refine ⟨e P, e Q, h2 _ h.1, h2 _ h.2.1, fun A _ _ y hy ↦ ?_⟩
  have := h.2.2 A (y ∘ e) (h3 A y hy)
  simpa only [Function.comp_apply, h1] using this

/-! ### The macro step -/

theorem exists_large {ι κ : Type} [Finite ι] [Finite κ] (v : ι → ℚ) (α β : κ → ℚ)
    (hα : ∀ j, 0 < α j) (h : Function.Injective fun j ↦ (α j, β j)) :
    ∃ t : ℚ, (∀ j, 0 < α j * t + β j) ∧ Function.Injective (fun j ↦ α j * t + β j) ∧
      ∀ j i, v i ≠ α j * t + β j := by
  have tend : ∀ j, Tendsto (fun t ↦ α j * t + β j) atTop atTop := fun j ↦
    tendsto_atTop_add_const_right _ (β j) (Tendsto.const_mul_atTop (hα j) tendsto_id)
  have h1 : ∀ᶠ t in atTop, ∀ j, 0 < α j * t + β j :=
    eventually_all.mpr fun j ↦ (tend j).eventually_gt_atTop 0
  have h2 : ∀ᶠ t in atTop, ∀ j j', α j * t + β j = α j' * t + β j' → j = j' := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun j' ↦ ?_
    by_cases hj : j = j'
    · exact .of_forall fun _ _ ↦ hj
    by_cases hs : α j = α j'
    · refine .of_forall fun t e ↦ absurd (h (Prod.ext hs ?_)) hj
      rw [hs] at e
      exact add_left_cancel e
    filter_upwards [eventually_ne_atTop ((β j' - β j) / (α j - α j'))] with t ht e
    refine absurd ?_ ht
    rw [eq_div_iff (sub_ne_zero.mpr hs)]
    linear_combination e
  have h3 : ∀ᶠ t in atTop, ∀ j i, v i ≠ α j * t + β j :=
    eventually_all.mpr fun j ↦ eventually_all.mpr fun i ↦
      ((tend j).eventually_gt_atTop (v i)).mono fun _ ↦ ne_of_lt
  obtain ⟨t, p1, p2, p3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨t, p1, fun j j' ↦ p2 j j', p3⟩

/-- Add the labels `Fin (k + 1)`: a free one and others given by formulas in the old values. -/
theorem step (s : State E a c) (k : ℕ)
    (φ : ∀ (A : Type) [CommRing A], (s.L → A) → A → Fin (k + 1) → A)
    (φ0 : ∀ (A : Type) [CommRing A] (y : s.L → A) (t : A), φ A y t 0 = t)
    (nat : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : A →+* B) (y : s.L → A) (t : A),
      φ B (ψ ∘ y) (ψ t) = ψ ∘ φ A y t)
    (new : List (Op (s.L ⊕ Fin (k + 1))))
    (iff : ∀ (A : Type) [CommRing A] (y : s.L → A) (z : Fin (k + 1) → A),
      SolOps s.zero s.one s.ops y → ((∀ o ∈ new, Holds (Sum.elim y z) o) ↔ z = φ A y (z 0)))
    (good : ∀ o ∈ new, Good (.inl s.zero) (.inl s.one) o)
    (α β : Fin (k + 1) → ℚ) (val : ∀ t j, φ ℚ s.v t j = α j * t + β j)
    (hα : ∀ j, 0 < α j) (hαβ : Function.Injective fun j ↦ (α j, β j)) :
    ∃ s' : State E a c, Ext s s' ∧ ∃ e : s.L ⊕ Fin (k + 1) → s'.L,
      (∀ j, e (.inr j) ≠ s'.zero) ∧ (∀ l, l ≠ s.zero → e (.inl l) ≠ s'.zero) ∧
      (∀ o ∈ new, mapOp e o ∈ s'.ops) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : s'.L → A), SolOps s'.zero s'.one s'.ops y →
        SolOps s.zero s.one s.ops (y ∘ e ∘ .inl) ∧ (∀ i, y (e (.inl (s.lab i))) = y (s'.lab i)) ∧
        ∀ o ∈ new, Holds (y ∘ e) o := by
  obtain ⟨t, tpos, tinj, tnew⟩ := exists_large s.v α β hα hαβ
  have sol : ∀ (A : Type) [CommRing A] (y : s.L ⊕ Fin (k + 1) → A),
      SolOps (.inl s.zero) (.inl s.one) (s.ops.map (mapOp .inl) ++ new) y ↔
        SolOps s.zero s.one s.ops (y ∘ .inl) ∧ ∀ o ∈ new, Holds y o := by
    intro A _ y
    simp only [SolOps, List.forall_mem_append, List.forall_mem_map, Function.comp_apply,
      and_assoc]
    rfl
  have build : ∀ (A : Type) [CommRing A] (y : s.L → A) (u : A), SolOps s.zero s.one s.ops y →
      SolOps (.inl s.zero) (.inl s.one) (s.ops.map (mapOp .inl) ++ new)
        (Sum.elim y (φ A y u)) := by
    intro A _ y u h
    refine (sol A _).mpr ⟨h, (iff A y _ h).mpr ?_⟩
    rw [φ0]
  have split : ∀ (A : Type) [CommRing A] (y : s.L ⊕ Fin (k + 1) → A),
      SolOps (.inl s.zero) (.inl s.one) (s.ops.map (mapOp .inl) ++ new) y →
        y ∘ .inr = φ A (y ∘ .inl) (y (.inr 0)) := by
    intro A _ y h
    obtain ⟨h1, h2⟩ := (sol A y).mp h
    refine (iff A _ (y ∘ .inr) h1).mp ?_
    rwa [Sum.elim_comp_inl_inr]
  let s' : State E a c :=
    { L := s.L ⊕ Fin (k + 1)
      ρ := Option s.ρ
      zero := .inl s.zero
      one := .inl s.one
      lab := fun i ↦ .inl (s.lab i)
      ops := s.ops.map (mapOp .inl) ++ new
      v := Sum.elim s.v fun j ↦ α j * t + β j
      pt := fun o ↦ o.elim t s.pt
      F := fun A _ _ x w ↦ Sum.elim (s.F A x (w ∘ some)) (φ A (s.F A x (w ∘ some)) (w none))
      G := fun A _ _ y ↦ s.G A (y ∘ .inl)
      H := fun A _ _ y o ↦ o.elim (y (.inr 0)) (s.H A (y ∘ .inl))
      sound := fun A _ _ x w hx ↦ build A _ _ (s.sound A x _ hx)
      back := fun A _ _ y hy ↦ by
        obtain ⟨h1, h2⟩ := s.back A _ ((sol A y).mp hy).1
        refine ⟨h1, ?_⟩
        change Sum.elim (s.F A _ (s.H A _)) (φ A (s.F A _ (s.H A _)) (y (.inr 0))) = y
        rw [h2, ← split A y hy, Sum.elim_comp_inl_inr]
      left := fun A _ _ x w hx ↦ by
        obtain ⟨h1, h2⟩ := s.left A x (w ∘ some) hx
        refine ⟨h1, funext fun o ↦ ?_⟩
        cases o with
        | none => exact φ0 A _ _
        | some j => exact congrFun h2 j
      natF := fun A B _ _ _ _ ψ x w ↦ by
        have h1 : s.F B (ψ ∘ x) ((ψ ∘ w) ∘ some) = ψ ∘ s.F A x (w ∘ some) :=
          s.natF A B ψ x (w ∘ some)
        have h2 := nat A B ψ.toRingHom (s.F A x (w ∘ some)) (w none)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
        change Sum.elim (s.F B _ _) (φ B (s.F B _ _) (ψ (w none))) = _
        rw [h1, h2, Sum.comp_elim]
      natG := fun A B _ _ _ _ ψ y ↦ s.natG A B ψ (y ∘ .inl)
      natH := fun A B _ _ _ _ ψ y ↦ funext fun o ↦ by
        cases o with
        | none => rfl
        | some j => exact congrFun (s.natH A B ψ (y ∘ .inl)) j
      value := fun A _ _ x w hx i ↦ s.value A x _ hx i
      marked := by
        change Sum.elim (s.F ℚ a s.pt) (φ ℚ (s.F ℚ a s.pt) t) = _
        rw [s.marked]
        exact congrArg _ (funext (val t))
      inj := s.inj.sumElim tinj fun i j ↦ tnew j i
      pos := by
        rintro (l | j) h
        · exact s.pos l fun e ↦ h (congrArg _ e)
        · exact tpos j
      big := s.big
      good := by
        intro o ho
        rcases List.mem_append.mp ho with ho | ho
        · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
          obtain ⟨g1, g2, g3⟩ := s.good o' ho'
          exact ⟨fun h ↦ g1 (Sum.inl_injective h), fun h ↦ g2 (Sum.inl_injective h),
            fun h ↦ ⟨fun e ↦ (g3 h).1 (Sum.inl_injective e),
              fun e ↦ (g3 h).2 (Sum.inl_injective e)⟩⟩
        · exact good o ho
      root := s.root }
  have down : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : s'.L → A),
      SolOps s'.zero s'.one s'.ops y →
        SolOps s.zero s.one s.ops (y ∘ Sum.inl) ∧ ∀ o ∈ new, Holds y o :=
    fun A _ _ y hy ↦ (sol A y).mp hy
  have ne : ∀ l, l ≠ s.zero → (Sum.inl l : s.L ⊕ Fin (k + 1)) ≠ .inl s.zero :=
    fun l hl h ↦ hl (Sum.inl_injective h)
  refine ⟨s', ⟨Sum.inl, fun _ ↦ rfl, ne, fun A _ _ y hy ↦ (down A y hy).1⟩, id,
    fun _ ↦ Sum.inr_ne_inl, ne, fun o ho ↦ List.mem_append_right _ ho, fun A _ _ y hy ↦ ?_⟩
  exact ⟨(down A y hy).1, fun _ ↦ rfl, (down A y hy).2⟩

/-! ### Handles -/

/-- `f` gets a handle after enlarging any state. -/
def Reach (E : Set (MvPolynomial σ ℚ)) (a : σ → ℚ) (c : σ → ℕ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ s : State E a c, ∃ s', Ext s s' ∧ Handle s' f

theorem handle_one (s : State E a c) : ∃ s', Ext s s' ∧ s'.ops ≠ [] ∧ Handle s' 1 := by
  obtain ⟨s', x, e, ne, -, mem, sol⟩ := step s 2
    (fun _ _ _ t ↦ ![t, t + t, 1 + (t + t)]) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ψ _ _ ↦ by ext j; fin_cases j <;> simp)
    [(true, .inr 0, .inr 0, .inr 1), (true, .inl s.one, .inr 1, .inr 2)]
    (fun A _ y z h ↦ by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, Holds, ite_true, Sum.elim_inl, Sum.elim_inr, h.2.1, funext_iff, Fin.forall_fin_succ,
        IsEmpty.forall_iff]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [h1, h2]⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [h2, h1]⟩)
    (by
      have : s.one ≠ s.zero := fun h ↦ by
        have := s.solv.2.1
        rw [h, s.solv.1] at this
        exact zero_ne_one this
      simpa [Good] using this)
    ![1, 2, 2] ![0, 0, 1]
    (fun t j ↦ by fin_cases j <;> simp <;> ring) (fun j ↦ by fin_cases j <;> norm_num)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  refine ⟨s', x, List.ne_nil_of_mem (mem _ (List.mem_cons_self ..)), e (.inr 2), e (.inr 0),
    ne _, ne _, fun A _ _ y hy ↦ ?_⟩
  obtain ⟨old, -, h⟩ := sol A y hy
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Holds, ite_true, Function.comp_apply] at h
  have o : y (e (.inl s.one)) = 1 := old.2.1
  rw [map_one]
  linear_combination -h.2 - h.1 + o

theorem handle_add {s : State E a c} {f g : MvPolynomial σ ℤ} {P₁ Q₁ P₂ Q₂ : s.L}
    (h₁ : Computes s P₁ Q₁ f) (h₂ : Computes s P₂ Q₂ g) :
    ∃ s', Ext s s' ∧ Handle s' (f + g) := by
  have p1 := s.pos _ h₁.1
  have q1 := s.pos _ h₁.2.1
  have p2 := s.pos _ h₂.1
  have q2 := s.pos _ h₂.2.1
  obtain ⟨s', x, e, ne, -, -, sol⟩ := step s 5
    (fun _ _ y t ↦ ![t, t + t, y Q₁ + t, y Q₁ + t + y Q₂, y P₁ + (t + t), y P₁ + (t + t) + y P₂])
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ψ _ _ ↦ by ext j; fin_cases j <;> simp)
    [(true, .inr 0, .inr 0, .inr 1), (true, .inl Q₁, .inr 0, .inr 2),
      (true, .inr 2, .inl Q₂, .inr 3), (true, .inl P₁, .inr 1, .inr 4),
      (true, .inr 4, .inl P₂, .inr 5)]
    (fun A _ y z _ ↦ by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, Holds, ite_true, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        ext j
        fin_cases j
        exacts [rfl, h1.symm, h2.symm, h3.symm.trans (by rw [← h2]; rfl),
          h4.symm.trans (by rw [← h1]; rfl), h5.symm.trans (by rw [← h4, ← h1]; rfl)]
      · intro h
        have c1 : z 1 = z 0 + z 0 := congrFun h 1
        have c2 : z 2 = y Q₁ + z 0 := congrFun h 2
        have c3 : z 3 = y Q₁ + z 0 + y Q₂ := congrFun h 3
        have c4 : z 4 = y P₁ + (z 0 + z 0) := congrFun h 4
        have c5 : z 5 = y P₁ + (z 0 + z 0) + y P₂ := congrFun h 5
        exact ⟨c1.symm, c2.symm, by rw [c3, c2], by rw [c4, c1], by rw [c5, c4]⟩)
    (by simpa [Good] using ⟨h₁.2.1, h₂.2.1, h₁.1, h₂.1⟩)
    ![1, 2, 1, 1, 2, 2]
    ![0, 0, s.v Q₁, s.v Q₁ + s.v Q₂, s.v P₁, s.v P₁ + s.v P₂]
    (fun t j ↦ by fin_cases j <;> simp <;> ring) (fun j ↦ by fin_cases j <;> norm_num)
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith)
  refine ⟨s', x, e (.inr 5), e (.inr 3), ne _, ne _, fun A _ _ y hy ↦ ?_⟩
  obtain ⟨old, lab, h⟩ := sol A y hy
  have v1 := h₁.2.2 A _ old
  have v2 := h₂.2.2 A _ old
  simp only [Function.comp_apply, lab] at v1 v2
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Holds, ite_true, Function.comp_apply] at h
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  rw [map_add]
  linear_combination v1 + v2 - c5 - c4 - c1 + 2 * c3 + 2 * c2

theorem handle_neg {s : State E a c} {f : MvPolynomial σ ℤ} {P Q : s.L} (h₁ : Computes s P Q f) :
    ∃ s', Ext s s' ∧ Handle s' (-f) := by
  have p := s.pos _ h₁.1
  have q := s.pos _ h₁.2.1
  obtain ⟨s', x, e, ne, -, -, sol⟩ := step s 3
    (fun _ _ y t ↦ ![t, y Q + t, y Q + t + (y Q + t), y Q + t + (y Q + t) - y P])
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ψ _ _ ↦ by ext j; fin_cases j <;> simp)
    [(true, .inl Q, .inr 0, .inr 1), (true, .inr 1, .inr 1, .inr 2),
      (true, .inl P, .inr 3, .inr 2)]
    (fun A _ y z _ ↦ by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, Holds, ite_true, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2, h3⟩
        ext j
        fin_cases j
        exacts [rfl, h1.symm, h2.symm.trans (by rw [← h1]; rfl),
          (eq_sub_of_add_eq' h3).trans (by rw [← h2, ← h1]; rfl)]
      · intro h
        have c1 : z 1 = y Q + z 0 := congrFun h 1
        have c2 : z 2 = y Q + z 0 + (y Q + z 0) := congrFun h 2
        have c3 : z 3 = y Q + z 0 + (y Q + z 0) - y P := congrFun h 3
        exact ⟨c1.symm, by rw [c2, c1], by rw [c3, c2, add_sub_cancel]⟩)
    (by simpa [Good] using ⟨h₁.2.1, h₁.1⟩)
    ![1, 1, 2, 2] ![0, s.v Q, 2 * s.v Q, 2 * s.v Q - s.v P]
    (fun t j ↦ by fin_cases j <;> simp <;> ring) (fun j ↦ by fin_cases j <;> norm_num)
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith)
  refine ⟨s', x, e (.inr 3), e (.inr 0), ne _, ne _, fun A _ _ y hy ↦ ?_⟩
  obtain ⟨old, lab, h⟩ := sol A y hy
  have v1 := h₁.2.2 A _ old
  simp only [Function.comp_apply, lab] at v1
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Holds, ite_true, Function.comp_apply] at h
  obtain ⟨c1, c2, c3⟩ := h
  rw [map_neg]
  linear_combination -v1 + c3 - c2 - 2 * c1

theorem handle_mul {s : State E a c} {f : MvPolynomial σ ℤ} {P Q : s.L} (h₁ : Computes s P Q f)
    (i : σ) : ∃ s', Ext s s' ∧ Handle s' (f * X i) := by
  have p := s.pos _ h₁.1
  have q := s.pos _ h₁.2.1
  have b := s.big i
  obtain ⟨s', x, e, ne, -, -, sol⟩ := step s 5
    (fun _ _ y t ↦ ![t, t + t, y Q + t, y P + (t + t), (y Q + t) * y (s.lab i),
      (y P + (t + t)) * y (s.lab i)])
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ψ _ _ ↦ by ext j; fin_cases j <;> simp)
    [(true, .inr 0, .inr 0, .inr 1), (true, .inl Q, .inr 0, .inr 2),
      (true, .inl P, .inr 1, .inr 3), (false, .inr 2, .inl (s.lab i), .inr 4),
      (false, .inr 3, .inl (s.lab i), .inr 5)]
    (fun A _ y z _ ↦ by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, Holds, ite_true, Bool.false_eq_true, ite_false, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        ext j
        fin_cases j
        exacts [rfl, h1.symm, h2.symm, h3.symm.trans (by rw [← h1]; rfl),
          h4.symm.trans (by rw [← h2]; rfl), h5.symm.trans (by rw [← h3, ← h1]; rfl)]
      · intro h
        have c1 : z 1 = z 0 + z 0 := congrFun h 1
        have c2 : z 2 = y Q + z 0 := congrFun h 2
        have c3 : z 3 = y P + (z 0 + z 0) := congrFun h 3
        have c4 : z 4 = (y Q + z 0) * y (s.lab i) := congrFun h 4
        have c5 : z 5 = (y P + (z 0 + z 0)) * y (s.lab i) := congrFun h 5
        exact ⟨c1.symm, c2.symm, by rw [c3, c1], by rw [c4, c2], by rw [c5, c3]⟩)
    (by simpa [Good] using ⟨h₁.2.1, h₁.1, s.ne_zero i, s.ne_one i⟩)
    ![1, 2, 1, 2, s.v (s.lab i), 2 * s.v (s.lab i)]
    ![0, 0, s.v Q, s.v P, s.v Q * s.v (s.lab i), s.v P * s.v (s.lab i)]
    (fun t j ↦ by fin_cases j <;> simp <;> ring)
    (fun j ↦ by fin_cases j <;> simp <;> linarith)
    (fun j j' h ↦ by
      fin_cases j <;> fin_cases j' <;> simp at h ⊢ <;> linarith)
  refine ⟨s', x, e (.inr 5), e (.inr 4), ne _, ne _, fun A _ _ y hy ↦ ?_⟩
  obtain ⟨old, lab, h⟩ := sol A y hy
  have v1 := h₁.2.2 A _ old
  simp only [Function.comp_apply, lab] at v1
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Holds, ite_true, Bool.false_eq_true, ite_false, Function.comp_apply, lab] at h
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  rw [map_mul, aeval_X]
  linear_combination y (s'.lab i) * v1 - c5 + 2 * c4 - y (s'.lab i) * c3 +
    2 * y (s'.lab i) * c2 - y (s'.lab i) * c1

theorem reach_one : Reach E a c 1 := fun s ↦ by
  obtain ⟨s', x, -, h⟩ := handle_one s
  exact ⟨s', x, h⟩

theorem reach_add {f g : MvPolynomial σ ℤ} (hf : Reach E a c f) (hg : Reach E a c g) :
    Reach E a c (f + g) := fun s ↦ by
  obtain ⟨s₁, x₁, P, Q, h⟩ := hf s
  obtain ⟨s₂, x₂, P₂, Q₂, h₂⟩ := hg s₁
  obtain ⟨P₁, Q₁, h₁⟩ := h.ext x₂
  obtain ⟨s₃, x₃, h₃⟩ := handle_add h₁ h₂
  exact ⟨s₃, (x₁.trans x₂).trans x₃, h₃⟩

theorem reach_neg {f : MvPolynomial σ ℤ} (hf : Reach E a c f) : Reach E a c (-f) := fun s ↦ by
  obtain ⟨s₁, x₁, P, Q, h⟩ := hf s
  obtain ⟨s₂, x₂, h₂⟩ := handle_neg h
  exact ⟨s₂, x₁.trans x₂, h₂⟩

theorem reach_mul {f : MvPolynomial σ ℤ} (hf : Reach E a c f) (i : σ) : Reach E a c (f * X i) :=
  fun s ↦ by
  obtain ⟨s₁, x₁, P, Q, h⟩ := hf s
  obtain ⟨s₂, x₂, h₂⟩ := handle_mul h i
  exact ⟨s₂, x₁.trans x₂, h₂⟩

theorem reach (f : MvPolynomial σ ℤ) : Reach E a c f := by
  have one : Reach E a c 1 := reach_one
  have zero : Reach E a c 0 := by
    have := reach_add one (reach_neg one)
    rwa [add_neg_cancel] at this
  induction f using MvPolynomial.induction_on with
  | C n =>
    induction n using Int.induction_on with
    | zero => rwa [map_zero]
    | succ n h => rw [map_add, map_one]; exact reach_add h one
    | pred n h => rw [map_sub, map_one, sub_eq_add_neg]; exact reach_add h (reach_neg one)
  | add p q hp hq => exact reach_add hp hq
  | mul_X p i hp => exact reach_mul hp i

/-! ### Imposing equations -/

theorem impose (s : State E a c) (g : MvPolynomial σ ℚ) (f : MvPolynomial σ ℤ) (d : ℚ)
    (hd : d ≠ 0) (hf : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A),
      aeval (fun i ↦ x i + (c i : A)) f = algebraMap ℚ A d * aeval x g)
    (hg : aeval a g = 0) (h : Handle s f) : Nonempty (State (insert g E) a c) := by
  obtain ⟨P, Q, -, hQ, hPQ⟩ := h
  have val : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : s.L → A),
      SolOps s.zero s.one s.ops y → y P - 2 * y Q = algebraMap ℚ A d * aeval (s.G A y) g := by
    intro A _ _ y hy
    rw [hPQ A y hy, ← hf]
    exact congrArg (fun z : σ → A ↦ aeval z f) (funext (s.value_sol hy))
  have sound : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A) (w : s.ρ → A),
      Sol (insert g E) A x → SolOps s.zero s.one ((true, Q, Q, P) :: s.ops) (s.F A x w) := by
    intro A _ _ x w hx
    have hx' : Sol E A x := fun p hp ↦ hx p (Set.mem_insert_of_mem _ hp)
    have h := s.sound A x w hx'
    refine ⟨h.1, h.2.1, List.forall_mem_cons.mpr ⟨?_, h.2.2⟩⟩
    have v := val A _ h
    rw [(s.left A x w hx').1, hx g (Set.mem_insert _ _), mul_zero] at v
    change s.F A x w Q + s.F A x w Q = s.F A x w P
    linear_combination -v
  have old : ∀ (A : Type) [CommRing A] (y : s.L → A),
      SolOps s.zero s.one ((true, Q, Q, P) :: s.ops) y →
        SolOps s.zero s.one s.ops y ∧ y Q + y Q = y P := by
    intro A _ y h
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h.2.2
    exact ⟨⟨h.1, h.2.1, h2⟩, h1⟩
  exact ⟨{
    L := s.L, ρ := s.ρ, zero := s.zero, one := s.one, lab := s.lab
    ops := (true, Q, Q, P) :: s.ops
    v := s.v, pt := s.pt, F := s.F, G := s.G, H := s.H
    sound := sound
    back := fun A _ _ y hy ↦ by
      obtain ⟨h1, h2⟩ := old A y hy
      obtain ⟨b1, b2⟩ := s.back A y h1
      refine ⟨fun p hp ↦ ?_, b2⟩
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · have v := val A y h1
        rw [← h2, two_mul, sub_self] at v
        exact ((isUnit_iff_ne_zero.mpr hd).map (algebraMap ℚ A)).mul_right_eq_zero.mp v.symm
      · exact b1 p hp
    left := fun A _ _ x w hx ↦ s.left A x w fun p hp ↦ hx p (Set.mem_insert_of_mem _ hp)
    natF := s.natF, natG := s.natG, natH := s.natH
    value := fun A _ _ x w hx ↦ s.value A x w fun p hp ↦ hx p (Set.mem_insert_of_mem _ hp)
    marked := s.marked, inj := s.inj, pos := s.pos, big := s.big
    good := List.forall_mem_cons.mpr ⟨⟨hQ, hQ, fun h ↦ Bool.noConfusion h⟩, s.good⟩
    root := fun p hp ↦ by
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hg
      · exact s.root p hp }⟩

/-! ### Translation and denominators -/

theorem exists_int (h : MvPolynomial σ ℚ) : ∃ d : ℕ, d ≠ 0 ∧ ∃ f : MvPolynomial σ ℤ,
    MvPolynomial.map (Int.castRingHom ℚ) f = C (d : ℚ) * h := by
  induction h using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.den, q.den_nz, C q.num, ?_⟩
    rw [map_C, ← map_mul, Rat.den_mul_eq_num, eq_intCast]
  | add p q hp hq =>
    obtain ⟨d, hd, f, hf⟩ := hp
    obtain ⟨e, he, g, hg⟩ := hq
    refine ⟨d * e, mul_ne_zero hd he, (e : MvPolynomial σ ℤ) * f + (d : MvPolynomial σ ℤ) * g, ?_⟩
    simp only [map_add, map_mul, map_natCast, hf, hg, Nat.cast_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨d, hd, f, hf⟩ := hp
    exact ⟨d, hd, f * X i, by rw [map_mul, map_X, hf, mul_assoc]⟩

theorem exists_shifted (c : σ → ℕ) (g : MvPolynomial σ ℚ) :
    ∃ (f : MvPolynomial σ ℤ) (d : ℚ), d ≠ 0 ∧ ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : σ → A),
      aeval (fun i ↦ x i + (c i : A)) f = algebraMap ℚ A d * aeval x g := by
  obtain ⟨d, hd, f, hf⟩ := exists_int (bind₁ (fun i ↦ X i - C (c i : ℚ)) g)
  refine ⟨f, d, Nat.cast_ne_zero.mpr hd, fun A _ _ x ↦ ?_⟩
  rw [← aeval_map_algebraMap ℚ, algebraMap_int_eq, hf, map_mul, aeval_C, aeval_bind₁]
  have : (fun i ↦ aeval (fun i ↦ x i + (c i : A)) (X i - C (c i : ℚ))) = x := by
    funext i
    rw [map_sub, aeval_X, aeval_C, map_natCast, add_sub_cancel_right]
  rw [this]

theorem exists_shift (n : ℕ) (a : Fin n → ℚ) : ∃ c : Fin n → ℕ,
    (∀ i, 2 < a i + c i) ∧ Function.Injective fun i ↦ a i + c i := by
  let S := ∑ i, |a i|
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * S + 2)
  have bound : ∀ i, |a i| ≤ S := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)
  have S0 : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ abs_nonneg (a j)
  have lt : ∀ i j : Fin n, i < j →
      a i + ((K * (i.val + 1) : ℕ) : ℚ) < a j + ((K * (j.val + 1) : ℕ) : ℚ) := by
    intro i j h
    have h' : (i.val : ℚ) + 1 ≤ j.val := by exact_mod_cast h
    have := (abs_le.mp (bound i)).2
    have := (abs_le.mp (bound j)).1
    have : (K : ℚ) * (i.val + 1 + 1) ≤ K * (j.val + 1) := by gcongr
    push_cast
    linarith
  refine ⟨fun i ↦ K * (i.val + 1), fun i ↦ ?_, fun i j h ↦ ?_⟩
  · have := (abs_le.mp (bound i)).1
    have : (K : ℚ) * 1 ≤ K * (i.val + 1) := by
      gcongr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    push_cast
    linarith
  · rcases lt_trichotomy i j with l | l | l
    · exact absurd h (lt i j l).ne
    · exact l
    · exact absurd h (lt j i l).ne'

/-- The labels `0`, `1` and the variables. -/
theorem base (a : σ → ℚ) (c : σ → ℕ) [Fintype σ] (big : ∀ i, 2 < a i + c i)
    (inj : Function.Injective fun i ↦ a i + c i) :
    Nonempty (State (∅ : Set (MvPolynomial σ ℚ)) a c) := by
  exact ⟨{
    L := Option (Option σ)
    ρ := Empty
    zero := none
    one := some none
    lab := fun i ↦ some (some i)
    ops := []
    v := fun l ↦ l.elim 0 fun m ↦ m.elim 1 fun i ↦ a i + c i
    pt := Empty.elim
    F := fun _ _ _ x _ l ↦ l.elim 0 fun m ↦ m.elim 1 fun i ↦ x i + c i
    G := fun _ _ _ y i ↦ y (some (some i)) - c i
    H := fun _ _ _ _ ↦ Empty.elim
    sound := fun _ _ _ _ _ _ ↦ ⟨rfl, rfl, by simp⟩
    back := fun A _ _ y hy ↦ by
      refine ⟨by simp [Sol], funext fun l ↦ ?_⟩
      rcases l with _ | _ | i
      · exact hy.1.symm
      · exact hy.2.1.symm
      · exact sub_add_cancel _ _
    left := fun A _ _ x w _ ↦ ⟨funext fun i ↦ add_sub_cancel_right _ _, funext fun j ↦ j.elim⟩
    natF := fun A B _ _ _ _ φ x w ↦ funext fun l ↦ by
      rcases l with _ | _ | i
      · exact (map_zero φ).symm
      · exact (map_one φ).symm
      · simp
    natG := fun A B _ _ _ _ φ y ↦ funext fun i ↦ by simp
    natH := fun A B _ _ _ _ φ y ↦ funext fun j ↦ j.elim
    value := fun _ _ _ _ _ _ _ ↦ rfl
    marked := rfl
    inj := by
      have two : ∀ i, a i + c i ≠ 0 ∧ a i + c i ≠ 1 := fun i ↦ by
        have := big i
        constructor <;> intro h <;> linarith
      rintro (_ | _ | i) (_ | _ | j) h
      · rfl
      · exact absurd h zero_ne_one
      · exact absurd h.symm (two j).1
      · exact absurd h one_ne_zero
      · rfl
      · exact absurd h.symm (two j).2
      · exact absurd h (two i).1
      · exact absurd h (two i).2
      · rw [inj h]
    pos := by
      rintro (_ | _ | i) h
      · exact absurd rfl h
      · exact one_pos
      · exact two_pos.trans (big i)
    big := big
    good := by simp
    root := by simp [Sol] }⟩

theorem exists_state (a : σ → ℚ) (c : σ → ℕ) [Fintype σ] (big : ∀ i, 2 < a i + c i)
    (inj : Function.Injective fun i ↦ a i + c i) (E : Finset (MvPolynomial σ ℚ))
    (root : ∀ g ∈ E, aeval a g = 0) : Nonempty (State (E : Set (MvPolynomial σ ℚ)) a c) := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [Finset.coe_empty]; exact base a c big inj
  | insert g T _ ih =>
    obtain ⟨s⟩ := ih fun p hp ↦ root p (Finset.mem_insert_of_mem hp)
    obtain ⟨f, d, hd, hf⟩ := exists_shifted c g
    obtain ⟨s', -, h⟩ := reach f s
    rw [Finset.coe_insert]
    exact impose s' g f d hd hf (root g (Finset.mem_insert_self _ _)) h

/-! ### The end -/

/-- Repeat an operation until there are at least `k`. -/
theorem pad (s : State E a c) (k : ℕ) : ∃ s' : State E a c, k ≤ s'.ops.length := by
  obtain ⟨s, -, ne, -⟩ := handle_one s
  obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ ne
  have mem : ∀ p, p ∈ List.replicate k o ++ s.ops ↔ p ∈ s.ops := fun p ↦ by
    rw [List.mem_append, or_iff_right_of_imp]
    intro h
    rw [List.eq_of_mem_replicate h]; exact ho
  have same : ∀ (A : Type) [CommRing A] (y : s.L → A),
      SolOps s.zero s.one (List.replicate k o ++ s.ops) y ↔ SolOps s.zero s.one s.ops y := by
    intro A _ y
    simp only [SolOps, mem]
  exact ⟨{ s with
    ops := List.replicate k o ++ s.ops
    sound := fun A _ _ x w hx ↦ (same A _).mpr (s.sound A x w hx)
    back := fun A _ _ y hy ↦ s.back A y ((same A y).mp hy)
    good := fun p hp ↦ s.good p ((mem p).mp hp) }, by simp⟩

theorem exists_numbering {L : Type} [Fintype L] {zero one : L} (h : zero ≠ one) :
    ∃ (N : ℕ) (e : Fin (N + 2) ≃ L), e 0 = zero ∧ e 1 = one := by
  classical
  have : 1 < Fintype.card L := Fintype.one_lt_card_iff.mpr ⟨_, _, h⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card L = N + 2 := ⟨Fintype.card L - 2, by lia⟩
  let e₀ := (Fintype.equivFinOfCardEq hN).symm
  let e₁ := (Equiv.swap 0 (e₀.symm zero)).trans e₀
  have z : e₁ 0 = zero := by simp [e₁]
  let e₂ := (Equiv.swap 1 (e₁.symm one)).trans e₁
  have n : e₁.symm one ≠ 0 := fun k ↦ h (by rw [← z, ← k, e₁.apply_symm_apply])
  refine ⟨N, e₂, ?_, by simp [e₂]⟩
  change e₁ (Equiv.swap 1 (e₁.symm one) 0) = zero
  rw [Equiv.swap_apply_of_ne_of_ne zero_ne_one n.symm, z]

/-- A state is a separated system, locally isomorphic to `E` with free coordinates. -/
theorem finish [Fintype σ] (s : State E a c) (k : ℕ) (hk : k ≤ s.ops.length) (p : Sys E →ₐ[ℚ] ℚ)
    (hp : ∀ i, p (Ideal.Quotient.mk _ (X i)) = a i) :
    ∃ (N M m : ℕ) (S : Ops N M) (v : Fin (N + 2) → ℚ) (h : Separated S v),
      k ≤ M ∧ LocIso (zeroSec p m) h.sol.hom := by
  have zo : s.zero ≠ s.one := fun h ↦ by
    have := s.solv.2.1
    rw [← h, s.solv.1] at this
    exact zero_ne_one this
  obtain ⟨N, e, e0, e1⟩ := exists_numbering zo
  let S : Ops N s.ops.length := ⟨fun m ↦ mapOp e.symm s.ops[m]⟩
  have tr : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (y : Fin (N + 2) → A),
      Sol (opEqs S) A y ↔ SolOps s.zero s.one s.ops (y ∘ e.symm) := by
    intro A _ _ y
    have z : e.symm s.zero = 0 := by rw [← e0, e.symm_apply_apply]
    have o : e.symm s.one = 1 := by rw [← e1, e.symm_apply_apply]
    have op : ∀ q : Op (Fin (N + 2)), aeval y (opPoly q) = 0 ↔ Holds y q := by
      rintro ⟨_ | _, i, j, l⟩ <;> simp [opPoly, Holds, sub_eq_zero]
    constructor
    · intro h
      refine ⟨?_, ?_, fun q hq ↦ ?_⟩
      · rw [Function.comp_apply, z]
        simpa using h (X 0) (.inl (.inl rfl))
      · rw [Function.comp_apply, o]
        simpa [sub_eq_zero] using h (X 1 - 1) (.inl (.inr rfl))
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hq
        exact (op _).mp (h _ (.inr ⟨⟨m, hm⟩, rfl⟩))
    · rintro ⟨h0, h1, h⟩ q ((rfl | rfl) | ⟨m, rfl⟩)
      · rw [aeval_X, ← z]; exact h0
      · rw [map_sub, aeval_X, map_one, sub_eq_zero, ← o]; exact h1
      · exact (op _).mpr (h _ (List.getElem_mem m.isLt))
  have back : ∀ (A : Type) (u : s.L → A), (u ∘ e) ∘ e.symm = u := fun A u ↦
    funext fun l ↦ congrArg u (e.apply_symm_apply l)
  have forth : ∀ (A : Type) (y : Fin (N + 2) → A), (y ∘ e.symm) ∘ e = y := fun A y ↦
    funext fun l ↦ congrArg y (e.symm_apply_apply l)
  have sep : Separated S (s.v ∘ e) := by
    have ne : ∀ (l : s.L) (j : Fin (N + 2)), l ≠ e j → e.symm l ≠ j := fun l j h k ↦
      h (by rw [← k, e.apply_symm_apply])
    refine ⟨(tr ℚ _).mpr (by rw [back]; exact s.solv), s.inj.comp e.injective, fun m _ ↦ ?_,
      fun m hm ↦ ?_⟩
    · obtain ⟨g1, g2, -⟩ := s.good _ (List.getElem_mem m.isLt)
      exact ⟨ne _ _ (e0 ▸ g1), ne _ _ (e0 ▸ g2)⟩
    · obtain ⟨g1, g2, g3⟩ := s.good _ (List.getElem_mem m.isLt)
      exact ⟨ne _ _ (e0 ▸ g1), ne _ _ (e0 ▸ g2), ne _ _ (e1 ▸ (g3 hm).1),
        ne _ _ (e1 ▸ (g3 hm).2)⟩
  refine ⟨N, _, Fintype.card s.ρ, S, _, sep, hk, ?_⟩
  have hroot : s.root.hom = p := sys_hom_ext fun i ↦ by
    rw [hom_X, hp]
  have iso := locIso_of_points_free (ρ := s.ρ) (E := E) (E' := opEqs S) 1 1
    (fun A _ _ x ↦ s.F A (x ∘ Sum.inl) (x ∘ Sum.inr) ∘ e)
    (fun A _ _ y ↦ Sum.elim (s.G A (y ∘ e.symm)) (s.H A (y ∘ e.symm)))
    (fun A _ _ x hx _ ↦ by
      refine ⟨(tr A _).mpr (by rw [back]; exact s.sound A _ _ hx), by simp, ?_⟩
      rw [back, (s.left A _ _ hx).1, (s.left A _ _ hx).2, Sum.elim_comp_inl_inr])
    (fun A _ _ y hy _ ↦ by
      obtain ⟨b1, b2⟩ := s.back A _ ((tr A y).mp hy)
      refine ⟨b1, by simp, ?_⟩
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, b2, forth])
    (fun A B _ _ _ _ φ x _ ↦ congrArg (· ∘ e) (s.natF A B φ (x ∘ Sum.inl) (x ∘ Sum.inr)))
    (fun A B _ _ _ _ φ y _ ↦ by
      have h1 : s.G B ((φ ∘ y) ∘ e.symm) = φ ∘ s.G A (y ∘ e.symm) := s.natG A B φ (y ∘ e.symm)
      have h2 : s.H B ((φ ∘ y) ∘ e.symm) = φ ∘ s.H A (y ∘ e.symm) := s.natH A B φ (y ∘ e.symm)
      rw [h1, h2, Sum.comp_elim])
    s.root sep.sol s.pt (by simp) (congrArg (· ∘ e) (by
      rw [Sum.elim_comp_inl, Sum.elim_comp_inr, s.marked]))
  rwa [hroot] at iso

end Pres

open Pres in
theorem presentation : Presentation := by
  intro k n I p
  obtain ⟨E, rfl⟩ := (IsNoetherian.noetherian I : I.FG)
  let a : Fin n → ℚ := fun i ↦ p (Ideal.Quotient.mk _ (X i))
  obtain ⟨c, big, inj⟩ := exists_shift n a
  obtain ⟨s⟩ := exists_state a c big inj E (sol_of_hom p)
  obtain ⟨s', hk⟩ := pad s k
  exact finish s' k hk p fun _ ↦ rfl

end Threshold
