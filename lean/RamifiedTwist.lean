import BenchmarkDescent

/-! Normalized degree and exponent arithmetic for the quadratic twist at the moving type III primes. -/

namespace RamifiedTwist

/-- Equal squared Petersson norms and the exact period-area change. -/
theorem normalized_degree {P area d : ℝ} (hd : d ≠ 0) (ha : area ≠ 0) :
    P/(area/d) = d*(P/area) := by
  field_simp

/-- At the two rational Mordell levels, the amount by which a degree upper
exponent exceeds the height slope differs by exactly one half. -/
theorem mordell_threshold (θ : ℝ) :
    θ-7/4 < 1/3 ↔ θ < 25/12 := by constructor <;> intro h <;> linarith

/-- X is log x and L is log d. The two choices of k are 5/2 and 7/2.
E absorbs the logarithmic and edge-of-strip errors. -/
theorem rational_frey_budget {X L k θ E C : ℝ}
    (lower : X+k*L ≤ 2*θ*L+E) (exceptional : 2*L ≤ X+C) :
    (2+k-2*θ)*L ≤ E+C := by linarith only [lower, exceptional]

theorem frey_thresholds (θ : ℝ) :
    (0 < 2+5/2-2*θ ↔ θ < 9/4) ∧
    (0 < 2+7/2-2*θ ↔ θ < 11/4) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem exponent_two {X L E : ℝ} (bound : X+(7/2)*L ≤ 4*L+E) :
    2*X ≤ L+2*E := by linarith

/-- An exceptional prime and an upper height budget bound log D with the strict
11/4 threshold. The budget includes any analytic errors in E. -/
theorem numericExceptional {x p D Y : ℕ} (hx : 0 < x) (hDpos : 0 < D)
    (hp : p.Prime) (hs : Squarefree D) (kernel : 169*x^2+1=D*Y^2)
    (divides : p^2 ∣ 169*x^2+1) (large : x^3 ≤ p^4)
    {θ E : ℝ} (strict : θ < 11/4)
    (budget : Real.log x + (7/2)*Real.log D ≤ 2*θ*Real.log D + E) :
    Real.log D ≤ (E + 2*Real.log 170)/(11/2-2*θ) := by
  have hn := BenchmarkDescent.exceptional_prime_bounds_kernel hx hp hs kernel divides large
  have h : (D:ℝ)^2 ≤ (170:ℝ)^2*(x:ℝ) := by exact_mod_cast hn
  have hD : 0 < (D:ℝ) := by exact_mod_cast hDpos
  have hX : 0 < (x:ℝ) := by exact_mod_cast hx
  have hh := Real.log_le_log (by positivity : 0 < (D:ℝ)^2) h
  rw [Real.log_mul (by positivity) hX.ne', Real.log_pow, Real.log_pow] at hh
  apply (le_div_iff₀ (by linarith : 0 < 11/2-2*θ)).mpr
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith only [hh,budget]

/-- The logarithmic factor in the upper period estimate decreases once
`log (2 * y) ≥ 1`. -/
theorem log_two_mul_div_antitone {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hlog : 1 ≤ Real.log (2 * y)) :
    Real.log (2 * x) / x ≤ Real.log (2 * y) / y := by
  have hx := lt_of_lt_of_le hy hyx
  have hratio : 1 ≤ x / y := (one_le_div hy).mpr hyx
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hmul := mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hlog)
  have hscale : 2 * x = (2 * y) * (x / y) := by field_simp
  have hlogx : Real.log (2 * x) ≤ (x / y) * Real.log (2 * y) := by
    rw [hscale, Real.log_mul (by positivity) (div_pos hx hy).ne']
    nlinarith only [h, hmul]
  apply (div_le_div_iff₀ hx hy).mpr
  calc
    _ ≤ ((x / y) * Real.log (2 * y)) * y := mul_le_mul_of_nonneg_right hlogx hy.le
    _ = _ := by field_simp

/-- Clear the period denominator in the normalized central-value equation
using the exceptional lower bound on `x`. -/
theorem central_value_period_transfer {x d C V Q L : ℝ} (J : ℕ)
    (hd : 0 < d) (hC : 0 ≤ C) (hex : (d / 85) ^ 2 ≤ x)
    (hlog : 1 ≤ Real.log (2 * (d / 85) ^ 2))
    (hperiod : V ≤ C * Real.log (2 * x) / (d ^ (3 / 2 : ℝ) * x))
    (hnorm : 2 * V * J = Real.sqrt Q * L) :
    Real.sqrt Q * L * d ^ 2 * d ^ (3 / 2 : ℝ) ≤
      2 * 85 ^ 2 * C * J * Real.log (2 * (d / 85) ^ 2) := by
  have hy : 0 < (d / 85) ^ 2 := by positivity
  have hx := lt_of_lt_of_le hy hex
  have hp := Real.rpow_pos_of_pos hd (3 / 2 : ℝ)
  have hb : V * d ^ (3 / 2 : ℝ) ≤ C * (Real.log (2 * x) / x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx, mul_assoc]
    exact (le_div_iff₀ (mul_pos hp hx)).mp hperiod
  have h := hb.trans (mul_le_mul_of_nonneg_left (log_two_mul_div_antitone hy hex hlog) hC)
  rw [← mul_div_assoc] at h
  have hclear := (le_div_iff₀ hy).mp h
  rw [← hnorm]
  nlinarith only [mul_le_mul_of_nonneg_right hclear (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]

/-- The factors of eight in the full real period product and the geometric
mean conductor cancel for an odd-negative and even-positive twist pair. -/
theorem mixed_period_conductor_product {P s V K N : ℝ}
    (period : P * s = 8 * V) (conductor : 8 * K = N * s ^ 2) :
    P * K = V * N * s := by
  linear_combination (P / 8) * conductor + (N * s / 8) * period

/-- In the logarithmic exceptional bound, the seed costs half its conductor
exponent and each independent multiplier costs a quarter of its d-exponent. -/
theorem mixed_twist_log_budget {logN logSeed logPlus logMinus logValue error s deltaPlus deltaMinus : ℝ}
    (exceptional : logValue ≤ -(3 / 4) * logN + (logSeed + logPlus + logMinus) / 2 + error)
    (seed : logSeed ≤ s * logN) (plus : logPlus ≤ (deltaPlus / 2) * logN)
    (minus : logMinus ≤ (deltaMinus / 2) * logN) :
    logValue ≤ (-3 / 4 + s / 2 + (deltaPlus + deltaMinus) / 4) * logN + error := by
  linarith only [exceptional, seed, plus, minus]

/-- Strict exponent saving against a central-product lower exponent of `-γ`. -/
theorem mixed_twist_saving (s deltaPlus deltaMinus γ : ℝ) :
    -3 / 4 + s / 2 + (deltaPlus + deltaMinus) / 4 < -γ ↔ 2 * s + deltaPlus + deltaMinus + 4 * γ < 3 := by
  constructor <;> intro h <;> linarith only [h]

/-- For a common multiplier, the product of the rational conductors is the
square of the field discriminant times the predicted relative conductor norm. -/
theorem mixed_base_change_conductor {N Q m t u : ℝ} (discriminant : Q = 8 * m * t) :
    (N * m^2 * u^2) * (N * t^2 * u^2) = Q^2 * (N * u^2 / 8)^2 := by
  rw [discriminant]
  ring

end RamifiedTwist

#print axioms RamifiedTwist.numericExceptional
#print axioms RamifiedTwist.normalized_degree
#print axioms RamifiedTwist.mordell_threshold
#print axioms RamifiedTwist.rational_frey_budget
#print axioms RamifiedTwist.frey_thresholds
#print axioms RamifiedTwist.exponent_two
#print axioms RamifiedTwist.log_two_mul_div_antitone
#print axioms RamifiedTwist.central_value_period_transfer
#print axioms RamifiedTwist.mixed_period_conductor_product
#print axioms RamifiedTwist.mixed_twist_log_budget
#print axioms RamifiedTwist.mixed_twist_saving
#print axioms RamifiedTwist.mixed_base_change_conductor
