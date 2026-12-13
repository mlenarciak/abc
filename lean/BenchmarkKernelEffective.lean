import BenchmarkEffective

/-!
The squarefree-kernel criterion also holds directly for every decomposition
F = D Y². This gives a strict inequality at exactly the benchmark constant.
-/
namespace TwoNorms.Benchmark
open Real UniqueFactorizationMonoid

theorem kernel_charge {b D Y : ℕ} (h : F b = D * Y ^ 2) :
    R b ^ 2 ≤ 377 ^ 2 * F b * D := by
  have hh : Y ^ 2 ∣ F b := by rw [h]; exact dvd_mul_left _ _
  apply Nat.le_of_mul_le_mul_left _ (F_pos b)
  calc
    _ = D * (Y * R b)^2 := by rw [h]; ring
    _ ≤ D * (377 * F b)^2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (radical_charge hh) 2)
    _ = _ := by ring

/-- A pointwise family of lower bounds, allowing D and Y to vary. -/
theorem effective_kernel {b D Y : ℕ} (hlog : LogRadicalBound)
    (h : F b = D * Y ^ 2) {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2)
    (hbig : (tower ⌈64000 / η⌉₊ : ℝ) ≤ log (F b)) :
    (1 - 2*η) * log (F b) < 2*log 377 + log D := by
  have hD : 0 < D := by
    have := F_pos b
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
    omega
  have hR : 0 < (R b : ℝ) := by exact_mod_cast R_pos b
  have hF : 0 < (F b : ℝ) := by exact_mod_cast F_pos b
  have H : (1 - η) * log (F b) < log (R b) := by
    unfold R
    rw [Nat.radical_eq_prod_primeFactors]
    exact hlog η hη hη' (A b) 1 (F b) (A_pos b) (by decide)
      (triple_sum b) (Nat.coprime_one_right _) hbig
  have H' := Real.log_le_log (by positivity)
    (show (R b : ℝ)^2 ≤ 377^2 * (F b : ℝ) * D by exact_mod_cast kernel_charge h)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hF.ne',
      Real.log_pow, Real.log_pow] at H'
  push_cast at H'
  linarith

theorem kernel_threshold {b D Y : ℕ} (hlog : LogRadicalBound)
    (h : F b = D * Y ^ 2) (hb : tower 170667 ≤ 6 * b) :
    170 ^ 2 * 29 ^ b < D ^ 2 := by
  have hH : (tower 170667 : ℝ) ≤ log (F b) :=
    (show (tower 170667 : ℝ) ≤ 6 * (b : ℝ) by exact_mod_cast hb).trans (height_lower b)
  have hc : ⌈64000 / (64000 / 170667 : ℝ)⌉₊ = 170667 := by norm_num
  have hK := effective_kernel hlog h (by norm_num : (0 : ℝ) < 64000 / 170667)
    (by norm_num) (by rw [hc]; exact hH)
  have hD : 0 < D := by
    have := F_pos b
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
    omega
  have hX : 0 < (29 : ℝ)^b := by positivity
  have h1 := Real.log_le_log (show (0 : ℝ) < 170 by norm_num)
    (show (170 : ℝ) ≤ 2 ^ 8 by norm_num)
  have h2 := Real.log_le_log (show (0 : ℝ) < 377 by norm_num)
    (show (377 : ℝ) ≤ 2 ^ 9 by norm_num)
  rw [Real.log_pow] at h1 h2
  push_cast at h1 h2
  have h3 := Real.log_le_log (pow_pos hX 2)
    (show ((29 : ℝ) ^ b)^2 ≤ (F b : ℝ) by
      exact_mod_cast (show (29 ^ b)^2 ≤ F b by unfold F; omega))
  rw [Real.log_pow] at h3
  push_cast at h3
  have hl : (16777216 : ℝ) ≤ tower 170667 := by
    exact_mod_cast tower_large (by decide : 1 ≤ 170667)
  have goal : (170 : ℝ)^2 * 29^b < (D : ℝ)^2 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hX.ne', Real.log_pow (170 : ℝ), Real.log_pow (D : ℝ)]
    push_cast
    linarith [Real.log_two_lt_d9]
  exact_mod_cast goal

#print axioms kernel_charge
#print axioms effective_kernel
#print axioms kernel_threshold

end TwoNorms.Benchmark
