module

/- Scalar optimization for four-party weighted two-cut costs.
The cap bound is proved from the spectral geometry in the accompanying
paper. This file begins with the explicit scalar hypotheses. -/

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ABCHeight.CutArc

@[expose] public section

/-- Constraints on the logs of two diagonal wires, after normalization. -/
def Cap (a p q : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ p^2 + q^2 ≤ 1 + a^2

/-- Diagonal lengths achieved by Euclidean parallelograms. -/
def Arc (a p q : ℝ) : Prop :=
  Cap a p q ∧ p^2 + q^2 = 1 + a^2

theorem swap {a p q : ℝ} (h : Cap a p q) : Cap a q p :=
  ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,by simpa only [add_comm (q^2) (p^2)] using h.2.2.2.2⟩

theorem endpoint {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1) : Arc a a 1 :=
  ⟨⟨h,h',zero_le_one,le_rfl,by linarith⟩,by linarith⟩

private theorem tangent {a p q : ℝ} (h : Cap a p q) : a*p + q ≤ a^2+1 := by
  nlinarith only [h.2.2.2.2, sq_nonneg (p-a), sq_nonneg (q-1)]

theorem right_max {a p q x y : ℝ} (h : Cap a p q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x ≤ a*y) :
    x*p+y*q ≤ x*a+y := by
  by_cases hp : p ≤ a
  · exact add_le_add (mul_le_mul_of_nonneg_left hp hx)
      (by simpa using mul_le_mul_of_nonneg_left h.2.2.2.1 hy)
  have hl := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (le_of_not_ge hp))
  have hr := mul_le_mul_of_nonneg_left (tangent h) hy
  linarith

theorem left_max {a p q x y : ℝ} (h : Cap a p q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : y ≤ a*x) :
    x*p+y*q ≤ x+y*a := by
  linarith [right_max (swap h) hy hx ht]

theorem centre_upper {a p q x y : ℝ} (h : Cap a p q) :
    x*p+y*q ≤ Real.sqrt ((1+a^2)*(x^2+y^2)) := by
  apply Real.le_sqrt_of_sq_le
  have hh := mul_le_mul_of_nonneg_right h.2.2.2.2 (add_nonneg (sq_nonneg x) (sq_nonneg y))
  nlinarith only [hh,sq_nonneg (x*q-y*p)]

theorem centre_max {a x y : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x^2+y^2)
    (ht : a*y ≤ x) (ht' : a*x ≤ y) :
    ∃ p q, Arc a p q ∧ x*p+y*q = Real.sqrt ((1+a^2)*(x^2+y^2)) := by
  let c := Real.sqrt ((1+a^2)/(x^2+y^2))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have he : c^2*(x^2+y^2) = 1+a^2 := by
    dsimp [c]
    rw [Real.sq_sqrt (div_nonneg (add_nonneg zero_le_one (sq_nonneg a)) hxy.le)]
    exact div_mul_cancel₀ _ hxy.ne'
  have he' : (c*x)^2 + (c*y)^2 = 1+a^2 := by linear_combination he
  have hp : c*x ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg ha hx) ht' 2
    have hh' : (c*x)^2*(x^2+y^2) ≤ 1*(x^2+y^2) := by
      linear_combination x^2 * he + hh
    nlinarith only [le_of_mul_le_mul_right hh' hxy,sq_nonneg (c*x-1)]
  have hq : c*y ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg ha hy) ht 2
    have hh' : (c*y)^2*(x^2+y^2) ≤ 1*(x^2+y^2) := by
      linear_combination y^2 * he + hh
    nlinarith only [le_of_mul_le_mul_right hh' hxy,sq_nonneg (c*y-1)]
  refine ⟨c*x,c*y,⟨⟨mul_nonneg hc hx,hp,mul_nonneg hc hy,hq,he'.le⟩,he'⟩,?_⟩
  have hval : x*(c*x)+y*(c*y) = c*(x^2+y^2) := by ring
  rw [hval]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg hc hxy.le)).mpr
  linear_combination -(x^2+y^2) * he

/-- At the long-mask endpoint the entire possible diagonal gain is
absorbed by the decrease in the output-mask price. -/
theorem tag_no_gain {α p q g j x y : ℝ} (h : Cap (2*α-1) p q)
    (hg : 2*g ≤ 1+p) (hj : 2*j ≤ 1+q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x ≤ (2*α-1)*y) :
    g*x + j*y ≤ α*x + y := by
  have h₁ := mul_le_mul_of_nonneg_right hg hx
  have h₂ := mul_le_mul_of_nonneg_right hj hy
  linarith [right_max h hx hy ht]

theorem strict_crossing {a p q : ℝ} (h : Cap a p q) (ha : a^2 < 1) : p+q < 2 := by
  nlinarith only [h.2.2.2.2,ha,sq_nonneg (p-1),sq_nonneg (q-1)]

end
end ABCHeight.CutArc

#print axioms ABCHeight.CutArc.centre_max
#print axioms ABCHeight.CutArc.tag_no_gain
#print axioms ABCHeight.CutArc.strict_crossing
