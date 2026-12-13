import BrightSpherePolynomial

/-!
# Polynomial features and directional derivatives
-/

noncomputable section
open Real MeasureTheory Filter Topology
open BrightABC.Sphere

namespace BrightABC.Harmonic

variable {I A : Type}

/-- Finite polynomial expressions in the coordinates. -/
inductive Poly : ((I → ℝ) → ℝ) → Prop
  | const (a : ℝ) : Poly (fun _ => a)
  | coord (j : I) : Poly (fun x => x j)
  | add {f g : (I → ℝ) → ℝ} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g : (I → ℝ) → ℝ} : Poly f → Poly g → Poly (fun x => f x * g x)

lemma Poly.sub {f g : (I → ℝ) → ℝ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((Poly.const (-1)).mul hg)

lemma Poly.sum (s : Finset A) {f : A → (I → ℝ) → ℝ} (hf : ∀ a, Poly (f a)) :
    Poly (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Poly.const 0 (I := I))
  | @insert a s h ih =>
    simp_rw [Finset.sum_insert h]
    exact (hf a).add ih

variable [DecidableEq I]

def D (i : I) (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ :=
  deriv (fun t => f (move x i t)) 0

@[simp] lemma move_zero (x : I → ℝ) (i : I) : move x i 0 = x := by
  ext j
  simp [move]

lemma Poly.deriv {f : (I → ℝ) → ℝ} (h : Poly f)
    (x : I → ℝ) (i : I) : HasDerivAt (fun t => f (move x i t)) (D i f x) 0 := by
  apply DifferentiableAt.hasDerivAt
  induction h with
  | const a => exact differentiableAt_const _
  | coord j => unfold move; fun_prop
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

lemma D_coord (i j : I) (x : I → ℝ) :
    D i (fun x => x j) x = if j = i then 1 else 0 := by
  have hh := (hasDerivAt_const (0 : ℝ) (x j)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (if j = i then 1 else 0))
  simpa only [zero_add, one_mul] using ((Poly.coord j).deriv x i).unique hh

lemma D_const (i : I) (x : I → ℝ) (c : ℝ) : D i (fun _ => c) x = 0 := by
  exact ((Poly.const c).deriv x i).unique (hasDerivAt_const _ _)

lemma Poly.D_add {f g : (I → ℝ) → ℝ} (hf : Poly f) (hg : Poly g)
    (i : I) (x : I → ℝ) :
    D i (fun x => f x + g x) x = D i f x + D i g x :=
  ((hf.add hg).deriv x i).unique ((hf.deriv x i).add (hg.deriv x i))

lemma Poly.D_mul {f g : (I → ℝ) → ℝ} (hf : Poly f) (hg : Poly g)
    (i : I) (x : I → ℝ) :
    D i (fun x => f x * g x) x = D i f x * g x + f x * D i g x := by
  simpa only [move_zero] using
    ((hf.mul hg).deriv x i).unique ((hf.deriv x i).mul (hg.deriv x i))

lemma Poly.grad {f : (I → ℝ) → ℝ} (h : Poly f) (i : I) : Poly (D i f) := by
  induction h with
  | const a => exact (show D i (fun _ => a) = fun _ => 0 from funext fun x => D_const i x a).symm ▸ Poly.const 0
  | coord j =>
    rw [show D i (fun x => x j) = fun _ => if j = i then 1 else 0 from funext (D_coord i j)]
    exact Poly.const _
  | @add f g hf hg h g' =>
    rw [show D i (fun x => f x + g x) = fun x => D i f x + D i g x from
      funext (hf.D_add hg i)]
    exact h.add g'
  | @mul f g hf hg h g' =>
    rw [show D i (fun x => f x * g x) = fun x => D i f x * g x + f x * D i g x from
      funext (hf.D_mul hg i)]
    exact (h.mul hg).add (hf.mul g')

lemma Poly.D_sub {f g : (I → ℝ) → ℝ} (hf : Poly f) (hg : Poly g)
    (i : I) (x : I → ℝ) :
    D i (fun x => f x - g x) x = D i f x - D i g x :=
  ((hf.sub hg).deriv x i).unique ((hf.deriv x i).sub (hg.deriv x i))

lemma Poly.D_scale {f : (I → ℝ) → ℝ} (hf : Poly f) (c : ℝ)
    (i : I) (x : I → ℝ) :
    D i (fun x => c * f x) x = c * D i f x := by
  rw [(Poly.const c).D_mul hf, D_const, zero_mul, zero_add]

lemma D_sum [Fintype A] {f : A → (I → ℝ) → ℝ} (hf : ∀ a, Poly (f a))
    (i : I) (x : I → ℝ) :
    D i (fun x => ∑ a, f a x) x = ∑ a, D i (f a) x :=
  ((Poly.sum Finset.univ hf).deriv x i).unique
    (HasDerivAt.fun_sum (fun a _ => (hf a).deriv x i))

variable [Fintype I]

omit [DecidableEq I] in
lemma Poly.dot (y : I → ℝ) : Poly (fun x => Sphere.dot x y) :=
  Poly.sum _ (f := fun i x => x i * y i) fun i => (Poly.coord i).mul (Poly.const _)

omit [DecidableEq I] in
lemma Poly.norm : Poly (fun x : I → ℝ => Sphere.dot x x) :=
  Poly.sum _ (f := fun i x => x i * x i) fun i => (Poly.coord i).mul (Poly.coord i)

lemma D_dot (x y : I → ℝ) (i : I) :
    D i (fun x => dot x y) x = y i := by
  have hh := (Poly.dot y).deriv x i
  simp_rw [dot_move] at hh
  simpa only [zero_add, one_mul] using hh.unique
    ((hasDerivAt_const _ _).add ((hasDerivAt_id' _).mul_const _))

lemma D_norm (x : I → ℝ) (i : I) :
    D i (fun x => dot x x) x = 2 * x i := by
  unfold dot
  rw [D_sum (f := fun j x => x j * x j) (fun j => (Poly.coord j).mul (Poly.coord j))]
  simp only [fun j => (Poly.coord j).D_mul (Poly.coord j), D_coord]
  simp [ite_mul, mul_ite, Finset.sum_add_distrib, two_mul]

abbrev Kernel (I : Type) := (I → ℝ) → (I → ℝ) → ℝ

def dx (K : Kernel I) (x y : I → ℝ) (i : I) := D i (fun x => K x y) x
def dd (K : Kernel I) (x y : I → ℝ) (i : I) := D i (fun y => dx K x y i) y
def euler (K : Kernel I) (x y : I → ℝ) : ℝ := ∑ i, x i * dx K x y i
def lower (K : Kernel I) (x y : I → ℝ) : ℝ := ∑ i, y i * dx K x y i
def mixed (K : Kernel I) (x y : I → ℝ) : ℝ := ∑ i, dd K x y i

/-- A finite family of polynomial features. -/
def Gram (K : Kernel I) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (p : A → (I → ℝ) → ℝ),
    (∀ a, Poly (p a)) ∧ ∀ x y, K x y = ∑ a, p a x * p a y

variable {K : Kernel I}

omit [DecidableEq I] [Fintype I] in
lemma Gram.symm (h : Gram K) (x y : I → ℝ) : K y x = K x y := by
  obtain ⟨A, _, p, _, he⟩ := h
  rw [he, he]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [DecidableEq I] [Fintype I] in
lemma Gram.poly (h : Gram K) (y : I → ℝ) : Poly (fun x => K x y) := by
  obtain ⟨A, _, p, hp, he⟩ := h
  simp_rw [he]
  exact Poly.sum _ (f := fun a x => p a x * p a y) fun a => (hp a).mul (Poly.const _)

omit [DecidableEq I] [Fintype I] in
lemma Gram.rpoly (h : Gram K) (x : I → ℝ) : Poly (K x) := by
  rw [show K x = fun y => K y x from funext (fun y => (h.symm x y).symm)]
  exact h.poly x

omit [Fintype I] in
lemma Gram.D_right (h : Gram K) (x y : I → ℝ) (i : I) :
    D i (K x) y = dx K y x i := by
  rw [show K x = fun y => K y x from funext (fun y => (h.symm x y).symm)]
  rfl

omit [Fintype I] in
lemma dx_repr [Fintype A] {p : A → (I → ℝ) → ℝ}
    (hp : ∀ a, Poly (p a)) (he : ∀ x y, K x y = ∑ a, p a x * p a y)
    (x y : I → ℝ) (i : I) : dx K x y i = ∑ a, D i (p a) x * p a y := by
  unfold dx
  simp_rw [he]
  rw [D_sum (f := fun a x => p a x * p a y) (fun a => (hp a).mul (Poly.const _))]
  simp only [fun a => (hp a).D_mul (Poly.const (p a y)), D_const, mul_zero, add_zero]

omit [Fintype I] in
lemma dd_repr [Fintype A] {p : A → (I → ℝ) → ℝ}
    (hp : ∀ a, Poly (p a)) (he : ∀ x y, K x y = ∑ a, p a x * p a y)
    (x y : I → ℝ) (i : I) : dd K x y i = ∑ a, D i (p a) x * D i (p a) y := by
  unfold dd
  simp_rw [dx_repr hp he]
  rw [D_sum (f := fun a y => D i (p a) x * p a y) (fun a => (Poly.const _).mul (hp a))]
  simp only [fun a => (hp a).D_scale (D i (p a) x)]

omit [Fintype I] in
lemma Gram.rdx (h : Gram K) (x : I → ℝ) (i : I) : Poly (fun y => dx K x y i) := by
  obtain ⟨A, _, p, hp, he⟩ := h
  simp_rw [dx_repr hp he]
  exact Poly.sum _ (f := fun a y => D i (p a) x * p a y)
    fun a => (Poly.const _).mul (hp a)

omit [DecidableEq I] [Fintype I] in
theorem Gram.psd {W : Type} [Fintype W] (h : Gram K) (u : W → I → ℝ) :
    Pos (fun x y => K (u x) (u y)) := by
  obtain ⟨A, _, p, _, he⟩ := h
  have hh : (∑ a, Matrix.vecMulVec (fun x => p a (u x))
      (star (fun x => p a (u x)))).PosSemidef :=
    Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_vecMulVec_self_star _
  unfold Pos
  convert hh using 1
  ext x y
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, he]

end BrightABC.Harmonic
