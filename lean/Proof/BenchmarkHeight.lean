import BenchmarkTransfer
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Direct transfer from a logarithmic radical bound. A hit forces
`8 log R ≤ 5 log F + 3 log 170 + 8 log 377`. We take η = 64000/170667,
so the gap between the lower and upper slopes is exactly 1/(8 * 170667).
-/
namespace TwoNorms.Benchmark
open Real

theorem hit_log_radical {b h : ℕ} (hh : Hits b h) :
    8 * log (R b) ≤ 5 * log (F b) + 3 * log 170 + 8 * log 377 := by
  have hR : 0 < (R b : ℝ) := by exact_mod_cast R_pos b
  have hF : 0 < (F b : ℝ) := by exact_mod_cast F_pos b
  have h1 := Real.log_le_log (by positivity)
    (show (29 : ℝ) ^ b * (R b : ℝ) ^ 4 ≤ 170 * 377 ^ 4 * (F b : ℝ) ^ 3
      by exact_mod_cast hit_radical hh)
  have h2 := Real.log_le_log hF
    (show (F b : ℝ) ≤ 170 * ((29 : ℝ) ^ b) ^ 2 by exact_mod_cast upper_F b)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow (R b : ℝ) 4,
    Real.log_pow (F b : ℝ) 3, Real.log_pow (377 : ℝ) 4] at h1
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
  push_cast at h1 h2
  linarith

theorem height_lower (b : ℕ) : 6 * (b : ℝ) ≤ log (F b) := by
  have h1 : (3 : ℝ) ≤ log 29 := by
    have H := Real.log_le_log (show 0 < exp 1 ^ 3 by positivity)
      (show exp 1 ^ 3 ≤ 29 from
        (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le 3).trans (by norm_num))
    norm_num [Real.log_pow] at H
    exact H
  have h2 : (29 ^ b : ℕ) ^ 2 ≤ F b := by unfold F; omega
  have h3 := Real.log_le_log (show 0 < ((29 : ℝ) ^ b) ^ 2 by positivity)
    (show ((29 : ℝ) ^ b) ^ 2 ≤ (F b : ℝ) by exact_mod_cast h2)
  rw [Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (b : ℝ) by positivity)]

private theorem log_constants : 3 * log 170 + 8 * log 377 < 96 := by
  have h1 := Real.log_le_log (show (0 : ℝ) < 170 by norm_num)
    (show (170 : ℝ) ≤ 2 ^ 8 by norm_num)
  have h2 := Real.log_le_log (show (0 : ℝ) < 377 by norm_num)
    (show (377 : ℝ) ≤ 2 ^ 9 by norm_num)
  rw [Real.log_pow] at h1 h2
  push_cast at h1 h2
  linarith [Real.log_two_lt_d9]

/-- If the indicated logarithmic bound holds at and above height H, every
hit has logarithmic height strictly below H. -/
theorem hit_below_height {b h H : ℕ} (hh : Hits b h) (hH : 16777216 ≤ H)
    (hlog : (H : ℝ) ≤ log (F b) →
      (1 - 64000 / 170667) * log (F b) < log (R b)) :
    log (F b) < (H : ℝ) := by
  by_contra! h
  have hH' : (16777216 : ℝ) ≤ H := by exact_mod_cast hH
  linarith [hit_log_radical hh, hlog h, log_constants]

theorem hit_index_bound {b h H : ℕ} (hh : Hits b h) (hH : 16777216 ≤ H)
    (hlog : (H : ℝ) ≤ log (F b) →
      (1 - 64000 / 170667) * log (F b) < log (R b)) :
    6 * b < H := by
  exact_mod_cast (height_lower b).trans_lt (hit_below_height hh hH hlog)

#print axioms hit_log_radical
#print axioms hit_index_bound

end TwoNorms.Benchmark
