import DegreeInduction

/-!
# Logarithms and the eight degree estimates

The main tables use midpoint cells. The shorter tables use left endpoints.
Only the rational charge and integral bounds enter from the finite checks.
-/

open Real

namespace ABCHeight.Descent

theorem parameters_of_log_bounds
    {base : ℕ} {f D B Ω A E t u : ℝ} (hf : 0 < f) (hf' : f < 1)
    (ha : 0 ≤ A) (he : 0 ≤ E)
    (ht : log (1/f) ≤ t) (hu : u ≤ log (1/f))
    (hl : D + f*Ω + A*f*(1+t) ≤ A)
    (hm : B + E ≤ f*base * (Ω+A*u)) :
    Parameters base f D B Ω A E := by
  refine ⟨hf, hf', ha, he, ?_, ?_⟩
  · linarith only [hl, mul_le_mul_of_nonneg_left ht (mul_nonneg ha hf.le)]
  · have hh := mul_le_mul_of_nonneg_left hu ha
    exact hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity))

theorem log_108 : 4.68212 ≤ log (1/(1/108)) ∧ log (1/(1/108)) ≤ 4.68214 := by
  rw [show (1:ℝ)/(1/108) = 2^2*3^3 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, log_pow]
  push_cast
  constructor
  · linarith only [log_two_gt_d9, log_three_gt_d9]
  · linarith only [log_two_lt_d9, log_three_lt_d9]

theorem log_60 : 4.09433 ≤ log (1/(1/60)) ∧ log (1/(1/60)) ≤ 4.09435 := by
  rw [show (1:ℝ)/(1/60) = 2^2*3*5 by norm_num,
    log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_pow]
  push_cast
  constructor
  · linarith only [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]
  · linarith only [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

theorem log_7 : 1.94591 ≤ log (1/(1/7)) ∧ log (1/(1/7)) ≤ 1.9459102 := by
  have ht := log_upper (show (0:ℝ) < 7 by norm_num)
    (show (0:ℝ) < 2*3^7/5^4 by norm_num)
  have hl := log_lower (show (0:ℝ) < 7 by norm_num)
    (show (0:ℝ) < 2*3^7/5^4 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_pow, log_pow] at ht hl
  norm_num at ht hl ⊢
  constructor
  · linarith only [hl, log_two_gt_d9, log_three_gt_d9, log_five_lt_d9]
  · linarith only [ht, log_two_lt_d9, log_three_lt_d9, log_five_gt_d9]

theorem log_4 : 1.38629 ≤ log (1/(1/4)) ∧ log (1/(1/4)) ≤ 1.3862944 := by
  rw [show (1:ℝ)/(1/4) = 2^2 by norm_num, log_pow]
  push_cast
  constructor
  · linarith only [log_two_gt_d9]
  · linarith only [log_two_lt_d9]

theorem prescribed_parameters :
    Parameters 106 (1/108) (8.661451) (2*8.661451) (3/2) 9.15712 2 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_108.2 log_108.1 (by norm_num) (by norm_num)

theorem counting_parameters :
    Parameters 58 (1/60) (2.727001) (2*2.727001) (3/8) 2.98686 2 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_60.2 log_60.1 (by norm_num) (by norm_num)

theorem square_prescribed_parameters :
    Parameters 6 (1/4) (45/8) (2*(45/8)+12) (3/2) 14.87261 0 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_4.2 log_4.1 (by norm_num) (by norm_num)

theorem square_counting_parameters :
    Parameters 6 (1/4) (27/16) (2*(27/16)+9/2) (3/8) 4.41531 0 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_4.2 log_4.1 (by norm_num) (by norm_num)

theorem quartic_prescribed_parameters :
    Parameters 12 (1/7) (657/98) (2*(657/98)+114/7) (3/2) 11.94561 0 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_7.2 log_7.1 (by norm_num) (by norm_num)

theorem quartic_counting_parameters :
    Parameters 12 (1/7) (405/196) (2*(405/196)+93/14) (3/8) 3.66033 0 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_7.2 log_7.1 (by norm_num) (by norm_num)

theorem cubic_prescribed_parameters :
    Parameters 12 (1/7) (1305/196) (2*(1305/196)+102/7) (3/2) 11.86633 0 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_7.2 log_7.1 (by norm_num) (by norm_num)

theorem cubic_counting_parameters :
    Parameters 12 (1/7) (801/392) (2*(801/392)+81/14) (3/8) 3.62069 0 := by
  exact parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    log_7.2 log_7.1 (by norm_num) (by norm_num)

end ABCHeight.Descent
