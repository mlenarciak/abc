import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Discrete prefix estimates

Bound weighted increments by elementary potentials, including the step
that straddles the real cutoff. The final prefix can exceed its target.
-/

noncomputable section

open Finset Real

namespace ABCHeight.Descent

def ratio (h x : ℝ) : ℝ := min 1 (h / x)

def mass (h x : ℝ) : ℝ :=
  if x ≤ h then x else h * (1 + log (x / h))

variable {x y h : ℝ}

theorem log_upper (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ x/y - 1 := by
  rw [← log_div hx.ne' hy.ne']
  exact log_le_sub_one_of_pos (by positivity)

theorem log_lower (hx : 0 < x) (hy : 0 < y) :
    1 - y/x ≤ log x - log y := by
  linarith only [log_upper hy hx]

theorem mass_step (hx : 0 < x) (hh : 0 < h) :
    ratio h x ≤ mass h x - mass h (x-1) := by
  unfold ratio mass
  by_cases hs : x ≤ h
  · rw [ite_eq_left hs, ite_eq_left (by linarith : x-1 ≤ h),
      min_eq_left ((one_le_div hx).2 hs)]
    linarith
  rw [ite_eq_right hs, min_eq_right ((div_le_one hx).2 (le_of_not_ge hs)),
    log_div hx.ne' hh.ne']
  by_cases ht : x-1 ≤ h
  · rw [ite_eq_left ht]
    have hcross : h/x ≤ h * (1 + (1 - h/x)) - (x-1) := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr ht)]
    linarith only [hcross, mul_le_mul_of_nonneg_left (log_lower hx hh) hh.le]
  have hm : 0 < x-1 := lt_trans hh (lt_of_not_ge ht)
  rw [ite_eq_right ht, log_div hm.ne' hh.ne']
  have ht' : 1 - (x-1)/x = 1/x := by field_simp; ring
  have hlog := log_lower hx hm
  rw [ht'] at hlog
  rw [show h/x = h * (1/x) by ring]
  linarith only [mul_le_mul_of_nonneg_left hlog hh.le]

end ABCHeight.Descent
