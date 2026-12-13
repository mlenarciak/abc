import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Numerical side of the finite rational construction in dimension 576.
The two inputs are the forward and inverse triangle bounds. This file
checks the scalar inequalities, independent of the matrix construction.
-/
namespace ABCHeight.Cyclic

open Real

noncomputable section

def q : ℝ := 24^15 + 48
def z : ℝ := 2560 / 2751
def height : ℝ := 16 * log 576 / z

theorem scalar_error : 1 / (24*q) + 1 / (q*(q-1)) < (576:ℝ)⁻¹ ^ 8 := by
  norm_num [q]

theorem scalar_size : q^23 / (2*24) + q^23 / (q-1) < (3/5:ℝ)*576^172 := by
  norm_num [q]

theorem size_exp : (3/5:ℝ)*576^172 < exp (10*height) := by
  have hh : (10:ℝ)*height = (172:ℕ)*log 576 - log 576 / 16 := by
    unfold height z
    push_cast
    ring
  rw [hh, exp_sub, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 576)]
  rw [lt_div_iff₀ (exp_pos _)]
  rw [mul_right_comm]
  apply mul_lt_of_lt_one_left (by positivity)
  have h : (exp (log 576 / 16))^16 = 576 := by
    rw [← exp_nat_mul]
    norm_num
    rw [show 16 * (log 576 / 16) = log 576 by ring, exp_log (by norm_num : (0:ℝ) < 576)]
  apply lt_of_pow_lt_pow_left₀ (n := 16) (by norm_num)
  rw [mul_pow, h]
  norm_num

theorem excess :
    (576:ℝ) / 24 - (16/15)*(1+20/z) = 1/120 := by
  norm_num [z]

theorem legal_height :
    0 < z ∧ z ≤ 1 ∧ 16 ≤ z * height ∧ log (576*576) = z * height / 8 ∧
    exp (-(z*height)/2) = (576:ℝ)⁻¹ ^ 8 := by
  have zh : z * height = 16 * log 576 := by unfold height z; ring
  have hl : 1 ≤ log 576 := by
    rw [le_log_iff_exp_le (by norm_num : (0:ℝ) < 576)]
    exact le_trans exp_one_lt_d9.le (by norm_num)
  rw [zh]
  refine ⟨by norm_num [z], by norm_num [z], by linarith, ?_, ?_⟩
  · rw [log_mul (by norm_num) (by norm_num)]
    ring
  · rw [show -(16 * log 576) / 2 = -((8:ℕ) * log 576) by push_cast; ring]
    rw [exp_neg, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 576), inv_pow]

#print axioms legal_height
#print axioms size_exp
#print axioms scalar_size
#print axioms scalar_error
#print axioms excess

end

end ABCHeight.Cyclic
