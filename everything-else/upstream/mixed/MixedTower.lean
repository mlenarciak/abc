import MixedCost
import ShiftCost

/-! Composition with the tower used in the integer effective estimate. -/

namespace ABCHeight.Shift

open Real TwoNorms.Benchmark Digits

private lemma mixed_tower_one (m : ℕ) : (1:ℝ) < tower m := by
  unfold tower
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact one_lt_pow₀ (by norm_num) (by positivity)

private lemma mixed_tower_log {m : ℕ} (hm : 1 ≤ m) :
    2.05 * (2:ℝ)^(50*m) ≤ log (log (tower m)) ∧
    log (log (tower m)) < 3 * (2:ℝ)^(50*m) := by
  have h : (2:ℝ)^6 ≤ 2^(50*m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hl : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h₀ : -1 ≤ log (log 2) := by
    have hh := Real.log_le_log (by norm_num) hl
    rw [Real.log_div (by norm_num) (by norm_num), log_one] at hh
    linarith [Real.log_two_lt_d9]
  have h₁ := Real.log_nonpos (by linarith : 0 ≤ log 2) (by linarith [Real.log_two_lt_d9])
  rw [log_tower]
  constructor
  · linarith only [h₀, h, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show 0 ≤ (2:ℝ)^(50*m) by positivity)]
  · linarith only [h₁, h, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (2:ℝ)^(50*m) by positivity)]


private lemma mixed_one {s : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) :
    1 < mixedCost s w :=
  ((show (1:ℝ) = exp 0 from Real.exp_zero.symm).trans_lt (exp_lt_exp.mpr (exp_pos _))).trans_le
    (mixed_range hs hw).1

theorem mixed_fits {s m : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : 23 * log s + 4 * log w + log (log s) + 66.09 ≤ (50:ℝ)*m*log 2) :
    mixedCost s w ≤ (tower m : ℝ) := by
  have h₀ := mixed_one hs hw
  have h₁ := mixed_tower_one m
  rw [← log_le_log_iff (zero_lt_one.trans h₀) (zero_lt_one.trans h₁),
    ← log_le_log_iff (log_pos h₀) (log_pos h₁)]
  have hc := (mixed_range hs hw).2
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans h₀),
    ← Real.log_le_iff_le_exp (log_pos h₀)] at hc
  refine hc.trans (le_trans ?_ (mixed_tower_log hm).1)
  have hs₁ : 1 < (s:ℝ) := by linarith only [hs]
  have hs₂ := log_pos hs₁
  have hl : (10:ℝ)^29 / 2 * (s:ℝ)^23 * w^4 * log s ≤ 2^(50*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, Real.log_two_gt_d9, log_ten_bounds.2]
  linarith only [hl,show 0 ≤ (s:ℝ)^23 * w^4*log s by positivity]

theorem mixed_below {s m : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : (50:ℝ)*m*log 2 ≤ 23 * log s + 4 * log w + 66.77) :
    (tower m : ℝ) < mixedCost s w := by
  have h₀ := mixed_one hs hw
  have h₁ := mixed_tower_one m
  rw [← log_lt_log_iff (zero_lt_one.trans h₁) (zero_lt_one.trans h₀),
    ← log_lt_log_iff (log_pos h₁) (log_pos h₀)]
  have hc := (mixed_range hs hw).1
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans h₀),
    ← Real.le_log_iff_exp_le (log_pos h₀)] at hc
  refine (mixed_tower_log hm).2.trans_le (le_trans ?_ hc)
  have hl := log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hs₁ : 1 < (s:ℝ) := by linarith only [hs]
  have hs₂ : 23 ≤ log s := by linarith only [hl,log_ten_bounds.1]
  have hu : (2:ℝ)^(50*m) ≤ 10^29 * (s:ℝ)^23 * w^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, log_ten_bounds.1]
  linarith only [hu, mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ (s:ℝ)^23 * w^4 by positivity),
    show 0 ≤ (s:ℝ)^23 * w^4 by positivity]


theorem mixed_below_large {s m : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (hs₂ : 160 ≤ log s) (h : (50:ℝ)*m*log 2 ≤ 23 * log s + 4 * log w + 69.5) :
    (tower m : ℝ) < mixedCost s w := by
  have h₀ := mixed_one hs hw
  have h₁ := mixed_tower_one m
  rw [← log_lt_log_iff (zero_lt_one.trans h₁) (zero_lt_one.trans h₀),
    ← log_lt_log_iff (log_pos h₁) (log_pos h₀)]
  have hc := (mixed_range hs hw).1
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans h₀),
    ← Real.le_log_iff_exp_le (log_pos h₀)] at hc
  refine (mixed_tower_log hm).2.trans_le (le_trans ?_ hc)
  have hu : (2:ℝ)^(50*m) ≤ (2^4 * 10^29) * (s:ℝ)^23 * w^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, log_ten_bounds.1, Real.log_two_gt_d9]
  linarith only [hu, mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ (s:ℝ)^23 * w^4 by positivity),
    show 0 ≤ (s:ℝ)^23 * w^4 by positivity]


theorem mixed_master {t w : ℝ} {m : ℕ} (ht : 23 ≤ t) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : 23 * max (23026/1000) t + 4 * log w +
      log (max (23026/1000) t + 1/10000) + 66.10 ≤ (50:ℝ)*m*log 2) :
    mixedCost (master t) w ≤ (tower m : ℝ) := by
  have hhi := master_upper ht
  have hp : 0 < log (master t) := by linarith only [ht, master_log t]
  apply mixed_fits (master_ge t) hw hm
  linarith only [h, hhi, log_le_log hp hhi]

#print axioms mixed_master
#print axioms mixed_below

end ABCHeight.Shift
