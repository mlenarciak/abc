import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite polygon identities and the interpolation dimension comparison
for prime power distributions at separated scales.
The analytic estimates and the Wronskian are in the written argument. -/

namespace TwoScalePolygon
open Finset

variable {ι : Type*} (s : Finset ι) (f g : ι → ℝ)

def xi : ℝ := ∑ i ∈ s, ∑ j ∈ s, min (f i * g j) (g i * f j)

def support (a b : ℝ) : ℝ := ∑ j ∈ s, max (a * g j) (b * f j)

theorem support_total
    (hf : ∑ i ∈ s, f i = 1) (hg : ∑ i ∈ s, g i = 1) :
    (∑ i ∈ s, support s f g (f i) (g i)) + xi s f g = 2 := by
  have e : (∑ i ∈ s, support s f g (f i) (g i)) + xi s f g =
      ∑ i ∈ s, ∑ j ∈ s, (f i * g j + g i * f j) := by
    unfold support xi
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact max_add_min _ _
  rw [e]
  simp only [sum_add_distrib, ← mul_sum, hf, hg, mul_one]
  norm_num


theorem overlap_square_le
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, min (f i) (g i)) ^ 2 ≤ xi s f g := by
  unfold xi
  rw [sq, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  apply le_min
  · exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (hf j hj) (hg j hj)) (hf i hi)
  · exact mul_le_mul (min_le_right _ _) (min_le_left _ _)
      (le_min (hf j hj) (hg j hj)) (hg i hi)

theorem support_bound (a b : ℝ) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1) :
    a * (∑ i ∈ s, t i * g i) + b * (∑ i ∈ s, (1 - t i) * f i) ≤
      support s f g a b := by
  unfold support
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := ht i hi
  have ha := mul_le_mul_of_nonneg_left
    (le_max_left (a * g i) (b * f i)) hl
  have hb := mul_le_mul_of_nonneg_left
    (le_max_right (a * g i) (b * f i)) (sub_nonneg.mpr hu)
  linarith only [ha,hb]

variable [LinearOrder ι]
def stepX (i : ι) : ℝ := ∑ j ∈ s, if j < i then g j else 0
def stepY (i : ι) : ℝ := ∑ j ∈ s, if j < i then 0 else f j


def stepArea (i : ι) : ℝ :=
  stepY s f i * (stepX s g i + g i) - stepX s g i * (stepY s f i - f i)

theorem step_support
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f i * g j ≤ g i * f j)
    (i : ι) (hi : i ∈ s) :
    stepArea s f g i = support s f g (f i) (g i) := by
  have e : stepArea s f g i = f i * stepX s g i + g i * stepY s f i := by
    unfold stepArea
    ring
  rw [e]
  unfold stepX stepY support
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases h : j < i
  · have hh : g i * f j ≤ f i * g j := by
      simpa only [mul_comm (g i),mul_comm (f i)] using hs j hj i hi h.le
    simp [h, max_eq_left hh]
  · simp [h, max_eq_right (hs i hi j hj (le_of_not_gt h))]

theorem area_plus_xi
    (hf : ∑ i ∈ s, f i = 1) (hg : ∑ i ∈ s, g i = 1)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → f i * g j ≤ g i * f j) :
    (∑ i ∈ s, stepArea s f g i) + xi s f g = 2 := by
  rw [sum_congr rfl (step_support s f g hs)]
  exact support_total s f g hf hg


omit [LinearOrder ι] in
theorem envelope
    (hf : ∑ i ∈ s, f i = 1) (hg : ∑ i ∈ s, g i = 1)
    (u v K : ℝ)
    (h : ∀ i ∈ s, f i * u + g i * v ≤ K * support s f g (f i) (g i)) :
    u + v ≤ K * (2 - xi s f g) := by
  have he := sum_le_sum h
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, hf, hg, one_mul, one_mul] at he
  rw [show 2 - xi s f g = ∑ i ∈ s, support s f g (f i) (g i) by
        linarith only [support_total s f g hf hg]]
  exact he

theorem dimension_surplus {A K σ d : ℝ}
    (hA : 1 ≤ 2*A) (hK : 1 ≤ K) (hg : 6 ≤ K * (d*σ - 2*A)) :
    3*K ≤ 2*σ*d*A*K^2 - (2*A*K+1)^2 := by
  have hk : 0 ≤ K := by linarith
  have h := mul_le_mul_of_nonneg_left hg
      (mul_nonneg (show 0 ≤ 2*A by linarith) hk)
  have he := mul_le_mul_of_nonneg_right hA hk
  linarith only [h,he,hK]

end TwoScalePolygon

#print axioms TwoScalePolygon.step_support
#print axioms TwoScalePolygon.area_plus_xi
#print axioms TwoScalePolygon.overlap_square_le
#print axioms TwoScalePolygon.support_bound
#print axioms TwoScalePolygon.envelope
#print axioms TwoScalePolygon.dimension_surplus
