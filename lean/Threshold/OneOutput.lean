import Threshold.Zigzag

/-! One output fails: the law scheme with one output is tame, and `x ^ 2 = 0` is not. -/

open MvPolynomial TrivSqZeroExt
open scoped DualNumber

namespace Threshold

/-! ### The Jacobi sum -/

section Cyc
variable {V W Z A : Type} [Fintype W] [CommRing A]

/-- Composition of `c` with an endomorphism of `V`. -/
def actV [Fintype V] (g : V → V → A) (c : V → W → Z → A) : V → W → Z → A :=
  fun u w z ↦ ∑ a, g u a * c a w z

/-- Composition of `b` with an endomorphism of `V` in both variables. -/
def actB [Fintype V] (g : V → V → A) (b : V → V → W → A) : V → V → W → A :=
  fun u v w ↦ ∑ a, ∑ a', g u a * g v a' * b a a' w

theorem cyc_add_left (b b' : V → V → W → A) (c : V → W → Z → A) (u v t : V) (z : Z) :
    cyc (fun u v w ↦ b u v w + b' u v w) c u v t z = cyc b c u v t z + cyc b' c u v t z := by
  simp only [cyc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem cyc_add_right (b : V → V → W → A) (c c' : V → W → Z → A) (u v t : V) (z : Z) :
    cyc b (fun u w z ↦ c u w z + c' u w z) u v t z = cyc b c u v t z + cyc b c' u v t z := by
  simp only [cyc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem cyc_smul_left (r : A) (b : V → V → W → A) (c : V → W → Z → A) (u v t : V) (z : Z) :
    cyc (fun u v w ↦ r * b u v w) c u v t z = r * cyc b c u v t z := by
  simp only [cyc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem cyc_smul_right (r : A) (b : V → V → W → A) (c : V → W → Z → A) (u v t : V) (z : Z) :
    cyc b (fun u w z ↦ r * c u w z) u v t z = r * cyc b c u v t z := by
  simp only [cyc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- An endomorphism of `W` moves from one bracket to the other. -/
theorem cyc_adj (p : W → W → A) (b : V → V → W → A) (c : V → W → Z → A) (u v t : V) (z : Z) :
    cyc (fun u v w ↦ ∑ w', b u v w' * p w' w) c u v t z =
      cyc b (fun u w z ↦ ∑ w', p w w' * c u w' z) u v t z := by
  simp only [cyc, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A change of basis of `V` preserves Jacobi. -/
theorem cyc_act [Fintype V] (g : V → V → A) {b : V → V → W → A} {c : V → W → Z → A}
    (h : ∀ u v t z, cyc b c u v t z = 0) (u v t : V) (z : Z) :
    cyc (actB g b) (actV g c) u v t z = 0 := by
  have key : ∀ (u v t : V), ∑ w, actB g b v t w * actV g c u w z =
      ∑ x, ∑ y, ∑ s, g u x * g v y * g t s * ∑ w, b y s w * c x w z := by
    intro u v t
    have : ∀ w, actB g b v t w * actV g c u w z =
        ∑ x, ∑ y, ∑ s, g u x * g v y * g t s * (b y s w * c x w z) := by
      intro w
      rw [mul_comm]
      simp only [actB, actV]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
  have e : ∀ (b : V → V → W → A) (c : V → W → Z → A) (u v t : V), cyc b c u v t z =
      ∑ w, b v t w * c u w z + ∑ w, b t u w * c v w z + ∑ w, b u v w * c t w z := by
    intro b c u v t; simp only [cyc, Finset.sum_add_distrib]
  rw [e, key u v t, key v t u, key t u v]
  have r₁ : ∑ x, ∑ y, ∑ s, g v x * g t y * g u s * ∑ w, b y s w * c x w z =
      ∑ x, ∑ y, ∑ s, g u x * g v y * g t s * ∑ w, b s x w * c y w z := by
    have : ∀ x, ∑ y, ∑ s, g v x * g t y * g u s * ∑ w, b y s w * c x w z =
        ∑ s, ∑ y, g v x * g t y * g u s * ∑ w, b y s w * c x w z := fun _ ↦ Finset.sum_comm
    simp only [this]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have r₂ : ∑ x, ∑ y, ∑ s, g t x * g u y * g v s * ∑ w, b y s w * c x w z =
      ∑ x, ∑ y, ∑ s, g u x * g v y * g t s * ∑ w, b x y w * c s w z := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [r₁, r₂]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  have := h x y s z
  rw [e] at this
  simp only [Finset.sum_add_distrib, this, mul_zero]

theorem cyc_map {B : Type} [CommRing B] (φ : A →+* B) (b : V → V → W → A) (c : V → W → Z → A)
    (u v t : V) (z : Z) : φ (cyc b c u v t z) =
      cyc (fun u v w ↦ φ (b u v w)) (fun u w z ↦ φ (c u w z)) u v t z := by
  simp [cyc]
end Cyc

/-! ### A generalized inverse -/

theorem exists_ginv {L V W : Type} [Field L] [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (C : Matrix V W L) : ∃ G : Matrix W V L, C * G * C = C := by
  let f := Matrix.toLin' C
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', hg'⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' g', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  refine LinearMap.ext fun x ↦ ?_
  have h1 : g' (f x) = g (f.rangeRestrict x) := congrArg (fun q ↦ q (f.rangeRestrict x)) hg'
  have h2 := congrArg (fun q ↦ (q (f.rangeRestrict x) : V → L)) hg
  change f (g' (f x)) = f x
  rw [h1]; exact h2

/-! ### Derivatives of a polynomial -/

section Deriv
variable {σ K L : Type} [CommRing K] [Field L] (j : K →+* L)

/-- The value of `f` at the tangent vector `v` at `x`. -/
noncomputable def tan (x v : σ → L) : MvPolynomial σ K →+* L[ε] :=
  eval₂Hom ((inlHom L L).comp j) fun i ↦ inl (x i) + inr (v i)

theorem tan_fst (x v : σ → L) (f : MvPolynomial σ K) : (tan j x v f).fst = eval₂ j x f := by
  have : ((fstHom L L L).toRingHom.comp (tan j x v)) = eval₂Hom j x := by
    ext i <;> simp [tan]
  exact congrArg (fun q : MvPolynomial σ K →+* L ↦ q f) this

/-- The derivative is additive in the tangent vector. -/
theorem tan_add (x v v' : σ → L) (f : MvPolynomial σ K) :
    (tan j x (v + v') f).snd = (tan j x v f).snd + (tan j x v' f).snd := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [tan]
  | add p q hp hq => simp only [map_add, snd_add, hp, hq]; ring
  | mul_X p i hp =>
    have hX : ∀ w : σ → L, tan j x w (X i) = inl (x i) + inr (w i) := fun w ↦ by simp [tan]
    simp only [map_mul, snd_mul, hp, tan_fst, hX]
    simp
    ring

/-- Polynomial arcs. -/
noncomputable def jet : Polynomial L →+* L[ε] :=
  Polynomial.eval₂RingHom (inlHom L L) (inr 1)

theorem jet_linear (a b : L) : jet (Polynomial.C a + Polynomial.X * Polynomial.C b) =
    inl a + inr b := by
  simp only [jet, map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X]
  ext <;> simp
end Deriv

/-! ### The law ring with one output -/

section Law
variable {V W : Type} [Fintype V] [Fintype W] {k : Type} [Field k]

/-- Values of the coordinates. -/
def coords {A : Type} (b : V → V → W → A) (c : V → W → Fin 1 → A) : Coord V W (Fin 1) → A
  | .inl (i, j, w) => b i j w
  | .inr (i, w, z) => c i w z

/-- The law equations. -/
structure IsLaw {A : Type} [CommRing A] (b : V → V → W → A) (c : V → W → Fin 1 → A) : Prop where
  diag : ∀ i w, b i i w = 0
  alt : ∀ i j w, b i j w + b j i w = 0
  jac : ∀ u v t z, cyc b c u v t z = 0

omit [Fintype V] in
/-- A law over `A` gives a point of the law ring. -/
theorem IsLaw.eval {A : Type} [CommRing A] (j : k →+* A) {b : V → V → W → A}
    {c : V → W → Fin 1 → A} (h : IsLaw b c) {f : MvPolynomial (Coord V W (Fin 1)) k}
    (hf : f ∈ Ideal.span (lawEqs k V W (Fin 1))) : eval₂Hom j (coords b c) f = 0 := by
  have : Ideal.span (lawEqs k V W (Fin 1)) ≤ RingHom.ker (eval₂Hom j (coords b c)) := by
    rw [Ideal.span_le]
    rintro f ((⟨i, w, rfl⟩ | ⟨i, i', w, rfl⟩) | ⟨u, v, t, z, rfl⟩)
    · simpa [genB, coords] using h.diag i w
    · simpa [genB, coords] using h.alt i i' w
    · have := h.jac u v t z
      rw [SetLike.mem_coe, RingHom.mem_ker, cyc_map]
      simpa [genB, genC, coords] using this
  exact this hf

omit [Fintype V] in
/-- The brackets of a point are a law. -/
theorem isLaw_of_hom {A : Type} [CommRing A] (φ : LawRing k V W (Fin 1) →+* A) :
    IsLaw (brB φ) (brC φ) := by
  have h0 : ∀ f ∈ lawEqs k V W (Fin 1), φ (Ideal.Quotient.mk _ f) = 0 := fun f hf ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hf), map_zero]
  refine ⟨fun i w ↦ h0 _ (.inl (.inl ⟨i, w, rfl⟩)), fun i j w ↦ ?_, fun u v t z ↦ ?_⟩
  · have := h0 _ (.inl (.inr ⟨i, j, w, rfl⟩))
    rwa [map_add, map_add] at this
  · have := h0 _ (.inr ⟨u, v, t, z, rfl⟩)
    rw [← RingHom.comp_apply, cyc_map] at this
    exact this

omit [Fintype V] in
/-- A nilpotent is killed by the velocity of every arc `(B + X B' + X² B'', C + X C')`. -/
theorem arc_eq_zero {L : Type} [Field L] (j : k →+* L) {b : V → V → W → Polynomial L}
    {c : V → W → Fin 1 → Polynomial L} (h : IsLaw b c)
    {f : MvPolynomial (Coord V W (Fin 1)) k}
    (hf : IsNilpotent (Ideal.Quotient.mk (Ideal.span (lawEqs k V W (Fin 1))) f))
    (x v : Coord V W (Fin 1) → L) (hx : ∀ i, jet (coords b c i) = inl (x i) + inr (v i)) :
    tan j x v f = 0 := by
  obtain ⟨n, hn⟩ := hf
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  have := h.eval (Polynomial.C.comp j) hn
  rw [map_pow] at this
  have h0 := eq_zero_of_pow_eq_zero this
  have e : tan j x v = jet.comp (eval₂Hom (Polynomial.C.comp j) (coords b c)) := by
    ext i
    · simp [tan, jet]
    · simp [tan, jet]
    · simp [tan, hx]
    · simp [tan, hx]
  rw [e, RingHom.comp_apply, h0, map_zero]

omit [Fintype V] in
theorem IsLaw.map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {b : V → V → W → A}
    {c : V → W → Fin 1 → A} (h : IsLaw b c) :
    IsLaw (fun u v w ↦ φ (b u v w)) fun u w z ↦ φ (c u w z) where
  diag i w := by rw [h.diag, map_zero]
  alt i j w := by rw [← map_add, h.alt, map_zero]
  jac u v t z := by rw [← cyc_map, h.jac, map_zero]

omit [Fintype V] in
/-- The linear part of a law over the dual numbers. -/
theorem IsLaw.lin {L : Type} [Field L] {b : V → V → W → L[ε]} {c : V → W → Fin 1 → L[ε]}
    (h : IsLaw b c) (u v t : V) (z : Fin 1) :
    cyc (fun u v w ↦ (b u v w).snd) (fun u w z ↦ (c u w z).fst) u v t z +
      cyc (fun u v w ↦ (b u v w).fst) (fun u w z ↦ (c u w z).snd) u v t z = 0 := by
  have := congrArg (sndHom L L) (h.jac u v t z)
  simp only [cyc, map_sum, map_add, map_zero, sndHom_apply, snd_mul] at this ⊢
  rw [← Finset.sum_add_distrib, ← this]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring

omit [Fintype V] in
/-- A linear arc of laws. -/
theorem IsLaw.arc {L : Type} [Field L] {b b' : V → V → W → L} {c c' : V → W → Fin 1 → L}
    (h : IsLaw b c) (hd : ∀ i w, b' i i w = 0) (ha : ∀ i j w, b' i j w + b' j i w = 0)
    (h₁ : ∀ u v t z, cyc b' c u v t z + cyc b c' u v t z = 0)
    (h₂ : ∀ u v t z, cyc b' c' u v t z = 0) :
    IsLaw (fun u v w ↦ Polynomial.C (b u v w) + Polynomial.X * Polynomial.C (b' u v w))
      fun u w z ↦ Polynomial.C (c u w z) + Polynomial.X * Polynomial.C (c' u w z) where
  diag i w := by simp [h.diag, hd]
  alt i j w := by
    have e₁ := congrArg Polynomial.C (h.alt i j w)
    have e₂ := congrArg Polynomial.C (ha i j w)
    rw [map_add, map_zero] at e₁ e₂
    linear_combination e₁ + Polynomial.X * e₂
  jac u v t z := by
    have e₀ := congrArg Polynomial.C (h.jac u v t z)
    have e₁ := congrArg Polynomial.C (h₁ u v t z)
    have e₂ := congrArg Polynomial.C (h₂ u v t z)
    rw [map_add] at e₁
    rw [cyc_map, map_zero] at e₀ e₂
    rw [cyc_map, cyc_map, map_zero] at e₁
    rw [cyc_add_left, cyc_add_right, cyc_add_right, cyc_smul_left, cyc_smul_left,
      cyc_smul_right, cyc_smul_right]
    linear_combination e₀ + Polynomial.X * e₁ + Polynomial.X ^ 2 * e₂

/-- Every law with one output over the dual numbers kills the nilpotents. -/
theorem dual_eq_zero {L : Type} [Field L] (j : k →+* L) {b : V → V → W → L[ε]}
    {c : V → W → Fin 1 → L[ε]} (h : IsLaw b c) {f : MvPolynomial (Coord V W (Fin 1)) k}
    (hf : IsNilpotent (Ideal.Quotient.mk (Ideal.span (lawEqs k V W (Fin 1))) f)) :
    tan j (fun i ↦ (coords b c i).fst) (fun i ↦ (coords b c i).snd) f = 0 := by
  classical
  let B₀ : V → V → W → L := fun u v w ↦ (b u v w).fst
  let B₁ : V → V → W → L := fun u v w ↦ (b u v w).snd
  let C₀ : V → W → Fin 1 → L := fun u w z ↦ (c u w z).fst
  let C₁ : V → W → Fin 1 → L := fun u w z ↦ (c u w z).snd
  have h₀ : IsLaw B₀ C₀ := h.map (fstHom L L L).toRingHom
  obtain ⟨G, hG⟩ := exists_ginv (Matrix.of fun u w ↦ C₀ u w 0)
  let M₀ : Matrix V W L := Matrix.of fun u w ↦ C₀ u w 0
  let M₁ : Matrix V W L := Matrix.of fun u w ↦ C₁ u w 0
  change M₀ * G * M₀ = M₀ at hG
  -- the first arc moves the basis of `V`
  let g : V → V → Polynomial L := fun u a ↦
    Polynomial.C (if u = a then 1 else 0) + Polynomial.X * Polynomial.C ((M₁ * G) u a)
  let b₁ := actB g fun u v w ↦ Polynomial.C (B₀ u v w)
  let c₁ := actV g fun u w z ↦ Polynomial.C (C₀ u w z)
  have hl := h₀.map (Polynomial.C : L →+* Polynomial L)
  have law₁ : IsLaw b₁ c₁ := by
    refine ⟨fun i w ↦ ?_, fun i j w ↦ ?_, cyc_act g hl.jac⟩
    · have e : b₁ i i w = ∑ a, ∑ a', g i a * g i a' * Polynomial.C (B₀ a a' w) := rfl
      rw [e, ← Finset.sum_product']
      refine Finset.sum_involution (fun p _ ↦ (p.2, p.1)) ?_ ?_ (by simp) (by simp)
      · intro p _
        linear_combination g i p.1 * g i p.2 * hl.alt p.1 p.2 w
      · rintro ⟨p, q⟩ _ hp he
        obtain rfl : q = p := congrArg Prod.fst he
        exact hp (by rw [hl.diag, mul_zero])
    · change ∑ a, ∑ a', g i a * g j a' * Polynomial.C (B₀ a a' w) +
        ∑ a, ∑ a', g j a * g i a' * Polynomial.C (B₀ a a' w) = 0
      rw [Finset.sum_comm (f := fun a a' ↦ g j a * g i a' * Polynomial.C (B₀ a a' w))]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      linear_combination g i p * g j q * hl.alt p q w
  have jg : ∀ u a, jet (g u a) = inl (if u = a then 1 else 0) + inr ((M₁ * G) u a) :=
    fun u a ↦ jet_linear _ _
  have jC : ∀ a : L, jet (Polynomial.C a) = inl a := fun a ↦ by simp [jet]
  have fb : ∀ u v w, (jet (b₁ u v w)).fst = B₀ u v w := by
    intro u v w
    change fstHom L L L (jet (∑ a, ∑ a', g u a * g v a' * Polynomial.C (B₀ a a' w))) = _
    simp [map_sum, map_mul, jg, jC]
  have fc : ∀ u w z, (jet (c₁ u w z)).fst = C₀ u w z := by
    intro u w z
    change fstHom L L L (jet (∑ a, g u a * Polynomial.C (C₀ a w z))) = _
    simp [map_sum, map_mul, jg, jC]
  have sc : ∀ u w, (jet (c₁ u w 0)).snd = (M₁ * G * M₀) u w := by
    intro u w
    change sndHom L L (jet (∑ a, g u a * Polynomial.C (C₀ a w 0))) = _
    rw [Matrix.mul_apply]
    simp [map_sum, map_mul, jg, jC, M₀, mul_comm]
  -- what is left
  let β : V → V → W → L := fun u v w ↦ B₁ u v w - (jet (b₁ u v w)).snd
  let D : V → W → Fin 1 → L := fun u w z ↦ C₁ u w z - (jet (c₁ u w z)).snd
  let p : W → W → L := fun w w' ↦ (G * M₀) w' w
  have hβd : ∀ i w, β i i w = 0 := fun i w ↦ by simp [β, B₁, h.diag, law₁.diag]
  have hβa : ∀ i j w, β i j w + β j i w = 0 := fun i j w ↦ by
    have e₁ := congrArg TrivSqZeroExt.snd (h.alt i j w)
    have e₂ := congrArg (fun q ↦ (jet q).snd) (law₁.alt i j w)
    simp only [map_add, snd_add, map_zero, snd_zero] at e₁ e₂
    simp only [β, B₁]
    linear_combination e₁ - e₂
  have hJ : ∀ u v t z, cyc β C₀ u v t z + cyc B₀ D u v t z = 0 := by
    intro u v t z
    have e₁ := h.lin u v t z
    have e₂ := (law₁.map jet).lin u v t z
    simp only [fb, fc] at e₂
    have e₃ := cyc_add_left β (fun u v w ↦ (jet (b₁ u v w)).snd) C₀ u v t z
    have e₄ := cyc_add_right B₀ D (fun u w z ↦ (jet (c₁ u w z)).snd) u v t z
    simp only [β, D, sub_add_cancel] at e₃ e₄
    change cyc B₁ C₀ u v t z + cyc B₀ C₁ u v t z = 0 at e₁
    change cyc _ C₀ u v t z + cyc B₀ _ u v t z = 0 at e₂
    linear_combination e₁ - e₂ - e₃ - e₄
  have hp₀ : (fun u w z ↦ ∑ w', p w w' * C₀ u w' z) = C₀ := by
    funext u w z
    obtain rfl : z = 0 := Subsingleton.elim _ _
    have := congrFun (congrFun hG u) w
    rw [Matrix.mul_assoc, Matrix.mul_apply] at this
    rw [← show M₀ u w = C₀ u w 0 from rfl, ← this]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hp₁ : (fun u w z ↦ ∑ w', p w w' * D u w' z) = 0 := by
    funext u w z
    obtain rfl : z = 0 := Subsingleton.elim _ _
    have e : (M₁ - M₁ * G * M₀) * (G * M₀) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (M₁ * G), ← Matrix.mul_assoc M₀, hG,
        ← Matrix.mul_assoc, sub_self]
    have := congrFun (congrFun e u) w
    rw [Matrix.mul_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun w' _ ↦ ?_) this
    rw [Matrix.sub_apply, ← sc]
    exact mul_comm _ _
  let γ : V → V → W → L := fun u v w ↦ ∑ w', β u v w' * p w' w
  have hγd : ∀ i w, γ i i w = 0 := fun i w ↦ by simp [γ, hβd]
  have hγa : ∀ i j w, γ i j w + γ j i w = 0 := fun i j w ↦ by
    simp only [γ, ← Finset.sum_add_distrib, ← add_mul, hβa, zero_mul, Finset.sum_const_zero]
  have hγ₀ : ∀ u v t z, cyc γ C₀ u v t z = cyc β C₀ u v t z := fun u v t z ↦ by
    rw [cyc_adj, hp₀]
  have hγ₁ : ∀ u v t z, cyc γ D u v t z = 0 := fun u v t z ↦ by
    rw [cyc_adj, hp₁]; simp [cyc]
  have law₂ := h₀.arc hγd hγa (fun u v t z ↦ by rw [hγ₀, hJ]) hγ₁
  have law₃ := h₀.arc (b' := fun u v w ↦ β u v w - γ u v w) (c' := fun _ _ _ ↦ 0)
    (fun i w ↦ by simp [hβd, hγd])
    (fun i j w ↦ by linear_combination hβa i j w - hγa i j w)
    (fun u v t z ↦ by
      have e := cyc_add_left (fun u v w ↦ β u v w - γ u v w) γ C₀ u v t z
      simp only [sub_add_cancel] at e
      have e' : cyc B₀ (fun _ _ _ ↦ 0) u v t z = 0 := by simp [cyc]
      rw [e']
      linear_combination -e - hγ₀ u v t z)
    (fun u v t z ↦ by simp [cyc])
  have z₁ := arc_eq_zero j law₁ hf (coords B₀ C₀)
    (coords (fun u v w ↦ (jet (b₁ u v w)).snd) fun u w z ↦ (jet (c₁ u w z)).snd) (by
      rintro (⟨u, v, w⟩ | ⟨u, w, z⟩)
      · exact TrivSqZeroExt.ext (by simp [coords, fb]) (by simp [coords])
      · exact TrivSqZeroExt.ext (by simp [coords, fc]) (by simp [coords]))
  have z₂ := arc_eq_zero j law₂ hf (coords B₀ C₀) (coords γ D) (by
      rintro (⟨u, v, w⟩ | ⟨u, w, z⟩) <;> exact jet_linear _ _)
  have z₃ := arc_eq_zero j law₃ hf (coords B₀ C₀) (coords (fun u v w ↦ β u v w - γ u v w) 0) (by
      rintro (⟨u, v, w⟩ | ⟨u, w, z⟩) <;> exact jet_linear _ _)
  have ex : (fun i ↦ (coords b c i).fst) = coords B₀ C₀ := by
    funext i; rcases i with ⟨u, v, w⟩ | ⟨u, w, z⟩ <;> rfl
  have ev : (fun i ↦ (coords b c i).snd) =
      coords (fun u v w ↦ (jet (b₁ u v w)).snd) (fun u w z ↦ (jet (c₁ u w z)).snd) +
        (coords γ D + coords (fun u v w ↦ β u v w - γ u v w) 0) := by
    funext i
    rcases i with ⟨u, v, w⟩ | ⟨u, w, z⟩ <;> simp [coords, β, D, B₁, C₁]
  rw [ex, ev]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [tan_fst, ← tan_fst j _ (coords γ D), z₂]
  · rw [tan_add, tan_add, z₁, z₂, z₃]; simp

/-- The law ring with one output is tame. -/
theorem law_tame : Tame (algebraMap k (LawRing k V W (Fin 1))) := by
  intro L _ φ hφ n hn
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective n
  have := dual_eq_zero ((fstHom L L L).toRingHom.comp (φ.comp (algebraMap k _)))
    (isLaw_of_hom φ) hn
  rw [← this, ← RingHom.comp_apply]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
  · refine TrivSqZeroExt.ext ?_ ?_
    · simp [tan]; rfl
    · refine (hφ a).trans ?_
      simp [tan]
  · rcases i with ⟨u, v, w⟩ | ⟨u, w, z⟩ <;>
      exact TrivSqZeroExt.ext (by simp [tan, coords]; rfl) (by simp [tan, coords]; rfl)

end Law

/-! ### The point with coordinate ring `ℂ[x] / (x ^ 2)` -/

/-- Theorem 1.1 (iii) fails for one output. -/
theorem not_smoothRealization_one : ¬ SmoothRealization 1 := by
  intro H
  let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {X 0 ^ 2}
  have hI : ∀ f ∈ I, eval (0 : Fin 1 → ℚ) f = 0 := by
    have : I ≤ RingHom.ker (eval (0 : Fin 1 → ℚ)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker]
    exact fun f hf ↦ this hf
  obtain ⟨d, w, x, -, -, -, hs⟩ := H 1 I 0 hI
  have ht := (Pointed.tame_iff hs).mpr (Pointed.tame_spec x law_tame)
  let J := I.map (MvPolynomial.map (algebraMap ℚ ℂ))
  have hJ : J = Ideal.span {X 0 ^ 2} := by simp [J, I, Ideal.map_span]
  let ψ : MvPolynomial (Fin 1) ℂ →+* ℂ[ε] := eval₂Hom (inlHom ℂ ℂ) fun _ ↦ inr 1
  have hψ : ∀ f ∈ J, ψ f = 0 := by
    have : J ≤ RingHom.ker ψ := by
      rw [hJ, Ideal.span_le, Set.singleton_subset_iff]
      simp [RingHom.mem_ker, ψ, pow_two]
    exact fun f hf ↦ this hf
  let φ : (MvPolynomial (Fin 1) ℂ ⧸ J) →+* ℂ[ε] := Ideal.Quotient.lift J ψ hψ
  have hfst : (fstHom ℂ ℂ ℂ).toRingHom.comp φ = complexPoint I 0 hI := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_)
    · change (ψ (C a)).fst = eval (fun i ↦ (((0 : Fin 1 → ℚ) i : ℚ) : ℂ)) (C a)
      simp [ψ]
    · change (ψ (X i)).fst = eval (fun i ↦ (((0 : Fin 1 → ℚ) i : ℚ) : ℂ)) (X i)
      simp [ψ]
  have h0 := ht.eq_zero _ φ (fun a ↦ by
      change (ψ (C a)).snd = 0
      simp [ψ])
    (fun a ha h ↦ ha (by
      change complexPoint I 0 hI a = 0
      rw [← hfst]; exact h)) (n := Ideal.Quotient.mk J (X 0))
    ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hJ]; exact Ideal.subset_span rfl⟩
  have : (ψ (X 0)).snd = 0 := congrArg TrivSqZeroExt.snd h0
  simp [ψ] at this

end Threshold
