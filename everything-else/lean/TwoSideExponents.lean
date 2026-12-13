import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Numerical margins for the nested-grid estimate. All dimensions below are
logarithmic exponents, prior to rounding the grid parameters.
-/

namespace TwoSideExponents

noncomputable section

def d (g e : ℝ) := g + 3*e
def a (g e : ℝ) := g + 2*e
def n (g e : ℝ) := g + 5*e
def b (g e : ℝ) := 2*g + 13*e
def w (g e : ℝ) := b g e + d g e - e
def h (g e : ℝ) := (3/2)*g + 5*e

/-- Order conditions, rank loss, archimedean cost after removing the unit
determinant and the two terms in the cumulative index comparison. -/
theorem margins (g e : ℝ) (hg : 0 ≤ g) (he : 0 < e)
    (hu : 2*g + 40*e < 1) :
    g < a g e ∧ a g e < d g e ∧ d g e < w g e ∧ w g e < 3/2 ∧
    b g e < 1 ∧ a g e < h g e ∧
    d g e + b g e - n g e + a g e - w g e = -2*e ∧
    d g e + b g e - n g e < 1 - 29*e ∧
    d g e + b g e - n g e + a g e - 1 - g < -27*e ∧
    w g e - 1 - g < -25*e ∧
    w g e - d g e < b g e - e/2 := by
  unfold w d a n b h
  repeat' apply And.intro
  all_goals linarith

private theorem exp_bounds (x : ℝ) (hx : 0 < x) :
    x - x^2 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) < x := by
  constructor
  · have hh : (x + 1) * Real.exp (-x) ≤ 1 := by
      calc
        _ ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hn : (0 : ℝ) ≤ x^2*x := mul_nonneg (sq_nonneg x) hx.le
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < x + 1 by linarith)
    nlinarith
  · linarith [Real.add_one_lt_exp (show -x ≠ 0 by linarith)]

private theorem lower (x e R : ℝ) (hx : 0 < x) (hu : x ≤ 1)
    (hR : 0 < R) (he : 1 ≤ e*R) :
    (x - e)/R ≤ 1 - Real.exp (-(x/R)) := by
  apply le_trans _ (exp_bounds _ (div_pos hx hR)).1
  have hsq : x^2 ≤ e*R := by nlinarith
  field_simp
  nlinarith

/-- The two positive archimedean margins, and inclusion of the common
minor in the second grid, prior to lower-order terms. -/
theorem arch (g e R : ℝ) (hg : 0 ≤ g) (he : 0 < e)
    (hu : 2*g + 40*e < 1) (hR : 0 < R) (hlarge : 1 ≤ e*R) :
    2*e/R ≤ 1 - Real.exp (-(b g e/R)) - 2*(1 - Real.exp (-(n g e/R))) ∧
    7*e/R ≤ 1 - Real.exp (-(b g e/R)) - h g e/R ∧
    1 - Real.exp (-(n g e/R)) < h g e/R := by
  have h₁ := lower (b g e) e R (by unfold b; linarith)
    (by unfold b; linarith) hR hlarge
  have h₂ := (exp_bounds (n g e/R) (div_pos (by unfold n; linarith) hR)).2
  refine ⟨?_, ?_, ?_⟩
  · have hi : 2*e/R = (b g e - e)/R - 2*(n g e/R) := by
      unfold b n
      ring
    linarith
  · have hi : 7*e/R ≤ (b g e - e)/R - h g e/R := by
      rw [← sub_div, div_le_div_iff_of_pos_right hR]
      unfold b h
      linarith
    linarith
  · exact h₂.trans_le (div_le_div_of_nonneg_right
      (by unfold n h; linarith) hR.le)

end

end TwoSideExponents
