import CostComparison

/-! Compare the exact parameter threshold with the original family of towers. -/
namespace ABCHeight
open Real TwoNorms.Benchmark

private theorem length_close {η : ℝ} (hη : 0 < η) (hi : η ≤ 1) :
    (length η : ℝ) ≤ exp (4000/η + 1/1000) := by
  have h1 : (4000:ℝ) ≤ 4000/η := (le_div_iff₀ hη).mpr (by linarith)
  have he := add_one_le_exp (4000/η)
  have hu : (length η : ℝ) < exp (4000/η) + 1 :=
    Nat.ceil_lt_add_one (exp_pos _).le
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  linarith

private theorem digits_fit {η : ℝ} {m : ℕ} (hη : 0 < η) (hi : η ≤ 1)
    (h : 1200000/η + 11 ≤ (50:ℝ)*m*log 2) :
    16384 * (length η : ℝ)^300 ≤ (2:ℝ)^(50*m) := by
  have hpow : (16384:ℝ) ≤ exp 10 := by
    rw [show (16384:ℝ) = 2^14 by norm_num,
      ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ exp 10 * (exp (4000/η + 1/1000))^300 :=
      mul_le_mul hpow (pow_le_pow_left₀ (by positivity) (length_close hη hi) _) (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← Real.le_log_iff_exp_le (by positivity), Real.log_pow]
      push_cast
      linarith [show (1200000:ℝ)/η = 300*(4000/η) by ring]

theorem upper {η : ℝ} {m : ℕ} (hη : 0 < η) (hi : η ≤ 1)
    (h : 1200000/η + 11 ≤ (50:ℝ)*m*log 2) :
    threshold η ≤ (tower m : ℝ) := by
  have H := digits_fit hη hi h
  have hL : 1 ≤ (length η : ℝ) := by linarith [length_min hη hi]
  have hS := one_le_pow₀ (n := 300) hL
  have hk : 0 < (digits (length η):ℝ) := by unfold digits; positivity
  apply fits_tower hk (show 1 ≤ 2*(length η : ℝ)^300 by linarith)
  · linarith only [hS,(log_digits (length η)).2]
  · linarith only [hS,H]

theorem lower {η : ℝ} {m : ℕ}
    (h : (50:ℝ)*m*log 2 ≤ 1200000/η) :
    (tower m : ℝ) < threshold η := by
  have H : (2:ℝ)^(50*m) ≤ (length η : ℝ)^300 := by
    calc
      _ ≤ (exp (4000/η))^300 := by
        rw [← exp_nat_mul, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
        push_cast
        linarith [show (1200000:ℝ)/η = 300*(4000/η) by ring]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  exact below_tower_cost (k := digits (length η)) (by unfold digits; positivity)
    (H.trans (log_digits (length η)).1)

/-- No log loss up to the benchmark slope reaches the preceding tower
through the original parameter interface. -/
theorem benchmark_minimal {η : ℝ} (hη : 0 < η) (h : η ≤ 3/8) :
    (tower 92332 : ℝ) < threshold η := by
  apply lower
  push_cast
  have H := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1200000) hη h)
  linarith [Real.log_two_lt_d9]

theorem benchmark_sharp :
    (tower 92332 : ℝ) < threshold (64000/170667) ∧
    threshold (64000/170667) ≤ (tower 92333 : ℝ) := by
  constructor
  · exact benchmark_minimal (by norm_num) (by norm_num)
  · apply upper (by norm_num) (by norm_num)
    push_cast
    linarith [Real.log_two_gt_d9]

theorem benchmark_bound {b h : ℕ} (hh : Hits b h) :
    6 * b < tower 92333 := by
  refine hit_index_bound hh (tower_large (by decide)) ?_
  intro hH
  unfold R
  rw [Nat.radical_eq_prod_primeFactors]
  exact radical_bound (by norm_num : (0:ℝ) < 64000/170667) (by norm_num)
    (A_pos b) (by decide) (triple_sum b) (Nat.coprime_one_right _) (benchmark_sharp.2.trans hH)

#print axioms upper
#print axioms lower
#print axioms benchmark_minimal
#print axioms benchmark_sharp
#print axioms benchmark_bound

end ABCHeight
