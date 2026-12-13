import BrightHarmonicCalculus

/-!
# Raising a homogeneous Gram kernel

The mixed derivative formula determines the exact recurrence coefficient.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open BrightABC.Sphere

namespace BrightABC.Harmonic

variable {I : Type} [Fintype I] [DecidableEq I] {K V : Kernel I}

def step (K V : Kernel I) (b : ℝ) : Kernel I := fun x y =>
  dot x y * K x y - b * (dot x x * (dot y y * V x y))

lemma Gram.raised (h : Gram K) (s : ℝ) :
    Gram (fun x y => dot x y * K x y - s * dot x x * lower K x y -
      s * dot y y * lower K y x + s ^ 2 * dot x x * dot y y * mixed K x y) := by
  obtain ⟨A, _, p, hp, he⟩ := h
  let v := fun (ia : I × A) (x : I → ℝ) =>
    x ia.1 * p ia.2 x - s * dot x x * D ia.1 (p ia.2) x
  refine ⟨I × A, inferInstance, v, ?_, ?_⟩
  · intro ia
    exact ((Poly.coord _).mul (hp ia.2)).sub
      (((Poly.const s).mul Poly.norm).mul ((hp ia.2).grad _))
  intro x y
  dsimp only
  rw [Fintype.sum_prod_type, he]
  unfold lower mixed
  simp_rw [dx_repr hp he, dd_repr hp he]
  rw [show dot x y = ∑ i, x i * y i from rfl, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun a _ => by unfold v; ring

lemma Gram.step (h : Gram K) (hv : Gram V) {d b : ℝ} (hd : 0 < d)
    (hl : ∀ x y, lower K x y = d * b * dot y y * V x y)
    (hm : ∀ x y, mixed K x y = d ^ 2 * b * V x y) :
    Gram (step K V b) := by
  convert h.raised d⁻¹ using 1
  funext x y
  rw [hl, hl, hm, hv.symm x y]
  unfold Harmonic.step
  field_simp
  ring

lemma step_dx (h : Gram K) (hv : Gram V) (b : ℝ) (x y : I → ℝ) (i : I) :
    dx (step K V b) x y i =
      y i * K x y + dot x y * dx K x y i -
      b * (2 * x i * (dot y y * V x y) + dot x x * (dot y y * dx V x y i)) := by
  unfold dx step
  have hp := (Poly.dot y).mul (h.poly y)
  have hq := Poly.norm.mul ((Poly.const (dot y y)).mul (hv.poly y))
  rw [hp.D_sub ((Poly.const b).mul hq), hq.D_scale, (Poly.dot y).D_mul (h.poly y),
    Poly.norm.D_mul ((Poly.const (dot y y)).mul (hv.poly y)),
    (hv.poly y).D_scale, D_dot, D_norm]

lemma step_dd (h : Gram K) (hv : Gram V) (b : ℝ) (x y : I → ℝ) (i : I) :
    dd (step K V b) x y i =
      (K x y + y i * dx K y x i) + (x i * dx K x y i + dot x y * dd K x y i) -
      b * (2 * x i * (2 * y i * V x y + dot y y * dx V y x i) +
        dot x x * (2 * y i * dx V x y i + dot y y * dd V x y i)) := by
  unfold dd
  simp_rw [step_dx h hv]
  have hp := (Poly.coord i).mul (h.rpoly x)
  have ht : Poly (dot x) := by
    rw [show dot x = fun y => dot y x from funext (dot_comm x)]
    exact Poly.dot x
  have ht' : D i (dot x) y = x i := by
    rw [show dot x = fun y => dot y x from funext (dot_comm x)]
    exact D_dot y x i
  have hq := ht.mul (h.rdx x i)
  have h₁ := Poly.norm.mul (hv.rpoly x)
  have h₂ := Poly.norm.mul (hv.rdx x i)
  have h₃ := ((Poly.const (2 * x i)).mul h₁).add ((Poly.const (dot x x)).mul h₂)
  rw [(hp.add hq).D_sub ((Poly.const b).mul h₃), hp.D_add hq,
    (Poly.coord i).D_mul (h.rpoly x), ht.D_mul (h.rdx x i),
    D_coord, ht', h.D_right, h₃.D_scale,
    ((Poly.const (2 * x i)).mul h₁).D_add ((Poly.const (dot x x)).mul h₂),
    h₁.D_scale, h₂.D_scale, Poly.norm.D_mul (hv.rpoly x),
    Poly.norm.D_mul (hv.rdx x i), D_norm, hv.D_right]
  simp

lemma step_euler (h : Gram K) (hv : Gram V) (b : ℝ) (x y : I → ℝ) :
    euler (step K V b) x y =
      dot x y * K x y + dot x y * euler K x y -
      b * (2 * dot x x * dot y y * V x y + dot x x * dot y y * euler V x y) := by
  unfold euler
  simp_rw [step_dx h hv]
  rw [show dot x y * K x y = (∑ i, x i * y i) * K x y from rfl, Finset.sum_mul,
    show 2 * dot x x = 2 * (∑ i, x i * x i) from rfl, Finset.mul_sum _ _ (2 : ℝ), Finset.sum_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma step_lower (h : Gram K) (hv : Gram V) (b : ℝ) (x y : I → ℝ) :
    lower (step K V b) x y =
      dot y y * K x y + dot x y * lower K x y -
      b * (2 * dot x y * dot y y * V x y + dot x x * dot y y * lower V x y) := by
  unfold lower
  simp_rw [step_dx h hv]
  rw [show dot y y * K x y = (∑ i, y i * y i) * K x y from rfl, Finset.sum_mul,
    show 2 * dot x y = 2 * (∑ i, x i * y i) from rfl, Finset.mul_sum _ _ (2 : ℝ), Finset.sum_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma step_mixed (h : Gram K) (hv : Gram V) (b : ℝ) (x y : I → ℝ) :
    mixed (step K V b) x y =
      (Fintype.card I * K x y + euler K y x) + (euler K x y + dot x y * mixed K x y) -
      b * (4 * dot x y * V x y + 2 * dot y y * lower V y x +
        (2 * dot x x * lower V x y + dot x x * dot y y * mixed V x y)) := by
  unfold euler lower mixed
  simp_rw [step_dd h hv]
  rw [show (Fintype.card I : ℝ) * K x y = ∑ _ : I, K x y by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  have ha : 4 * dot x y * V x y = ∑ i, 4 * (x i * y i) * V x y := by
    unfold dot
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [ha]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end BrightABC.Harmonic
