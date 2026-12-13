import OptimalCaseHeight
import BenchmarkKernelEffective

/-! Compare the fixed numerical tower to the cost of a digit parameter.
The exponent comparisons use only rational bounds on log 2 and log 5. -/
namespace ABCHeight
open Real TwoNorms.Benchmark

theorem log_ten_bounds : 2.30258 < log 10 ∧ log 10 < 2.30259 := by
  rw [Real.log_ten_eq]
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
    Real.log_five_lt_d9, Real.log_five_gt_d9]

theorem log_digits (s : ℕ) :
    (s:ℝ)^300 ≤ log (digits s) ∧ log (digits s) ≤ (s:ℝ)^300 + 1 := by
  let L := (s:ℝ)^300/log 2
  have lb : L ≤ ⌈L⌉₊ := Nat.le_ceil L
  have ub : (⌈L⌉₊:ℝ) ≤ L + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (by positivity) log2pos.le)).le
  have h : log (digits s) = (⌈L⌉₊:ℝ) * log 2 := by
    unfold digits
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [h]
  refine ⟨(div_le_iff₀ log2pos).mp lb, ?_⟩
  apply (mul_le_mul_of_nonneg_right ub log2pos.le).trans
  rw [add_mul, one_mul, show L * log 2 = (s:ℝ)^300 from div_mul_cancel₀ _ log2pos.ne']
  linarith [Real.log_two_lt_d9]

theorem log_threshold (η : ℝ) :
    log (log (threshold η)) = log 1000 + 10000 * log (digits (length η)) := by
  have h : 0 < (digits (length η) : ℝ) := by unfold digits; positivity
  rw [threshold, cost, Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  rfl

theorem log_tower (m : ℕ) :
    log (log (tower m)) = 3 * ((2:ℝ)^(50*m) * log 2) + log (log 2) := by
  have h := log2pos
  unfold tower
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) h.ne', Real.log_pow, Real.log_pow]
  push_cast
  rw [← pow_mul, mul_comm m 50]

private theorem raw_compare {k : ℕ} (hk : 0 < (k : ℝ)) (m : ℕ) :
    exp (1000 * (k : ℝ)^10000) ≤ (tower m : ℝ) ↔
      log 1000 + 10000*log k ≤ 3 * ((2:ℝ)^(50*m) * log 2) + log (log 2) := by
  have lower : (1:ℝ) < tower m := by
    unfold tower
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  have hlo : 1 < exp (1000 * (k : ℝ)^10000) := by rw [Real.one_lt_exp_iff]; positivity
  rw [← log_tower, ← Real.log_le_log_iff (exp_pos _) (zero_lt_one.trans lower),
    ← Real.log_le_log_iff (log_pos hlo) (log_pos lower), log_exp,
    Real.log_mul (by norm_num : (1000:ℝ) ≠ 0) (by positivity), Real.log_pow, Nat.cast_ofNat]

theorem fits_tower {k m : ℕ} (hk : 0 < (k : ℝ)) {Y : ℝ} (hY : 1 ≤ Y)
    (hu : log k ≤ Y) (hm : 8000*Y ≤ (2:ℝ)^(50*m)) :
    exp (1000 * (k : ℝ)^10000) ≤ (tower m : ℝ) := by
  have hl : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have he : -1 ≤ log (log 2) := by
    have := Real.log_le_log (by norm_num) hl
    rw [Real.log_div (by norm_num) (by norm_num), log_one] at this
    linarith [Real.log_two_lt_d9]
  apply (raw_compare hk m).mpr
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (2:ℝ)^(50*m) by positivity),
    hm,hY,he,Real.log_le_sub_one_of_pos (show (0:ℝ)<1000 by norm_num),
    hu]

theorem below_tower_cost {k m : ℕ} (hk : 0 < (k : ℝ)) (hm : (2:ℝ)^(50*m) ≤ log k) :
    (tower m : ℝ) < exp (1000 * (k:ℝ)^10000) := by
  have h2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 := Real.log_nonpos log2pos.le h2
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 1000)
  by_contra! hh
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2:ℝ)^(50*m) by positivity)
  linarith only [h3,h4,h5,hm,(raw_compare hk m).mp hh,
    (show 0 ≤ (2:ℝ)^(50*m) by positivity)]

theorem first_at_floor :
    (tower 199 : ℝ) < cost (10^10) ∧ cost (10^10) ≤ (tower 200 : ℝ) := by
  have hk : 0 < (digits (10^10):ℝ) := by unfold digits; positivity
  obtain ⟨hl,hu⟩ := log_digits (10^10)
  have he : (((10^10:ℕ):ℝ))^300 = (10:ℝ)^3000 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  rw [he] at hl hu
  constructor
  · apply below_tower_cost hk
    apply le_trans _ hl
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [log_ten_bounds.1, Real.log_two_lt_d9]
  · have hs : (1:ℝ) ≤ 10^3000 := one_le_pow₀ (by norm_num)
    apply fits_tower hk (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) hs)
      (by rw [two_mul]; exact hu.trans (add_le_add le_rfl hs))
    have hh : (8000:ℝ)*(2*10^3000) ≤ 16384*10^3000 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    apply hh.trans
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      show (16384:ℝ) = 2^14 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [log_ten_bounds.2, Real.log_two_gt_d9]

#print axioms first_at_floor
end ABCHeight
