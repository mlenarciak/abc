import BezoutCost
import ShiftCost

/-! Composition with the tower used in the integer effective estimate. -/

namespace ABCHeight.Shift

open Real TwoNorms.Benchmark Digits

private lemma bezout_tower_one (m : ℕ) : (1:ℝ) < tower m := by
  unfold tower
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact one_lt_pow₀ (by norm_num) (by positivity)

private lemma bezout_tower_log {m : ℕ} (hm : 1 ≤ m) :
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


private lemma bezout_one {s : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) :
    1 < bezoutCost s w :=
  ((show (1:ℝ) = exp 0 from Real.exp_zero.symm).trans_lt (exp_lt_exp.mpr (exp_pos _))).trans_le
    (bezout_range hs hw).1

theorem bezout_fits {s m : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : 19 * log s + 4 * log w + log (log s) + 71.49 ≤ (50:ℝ)*m*log 2) :
    bezoutCost s w ≤ (tower m : ℝ) := by
  have h₀ := bezout_one hs hw
  have h₁ := bezout_tower_one m
  rw [← log_le_log_iff (zero_lt_one.trans h₀) (zero_lt_one.trans h₁),
    ← log_le_log_iff (log_pos h₀) (log_pos h₁)]
  have hc := (bezout_range hs hw).2
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans h₀),
    ← Real.log_le_iff_le_exp (log_pos h₀)] at hc
  refine hc.trans (le_trans ?_ (bezout_tower_log hm).1)
  have hs₁ : 1 < (s:ℝ) := by linarith only [hs]
  have hs₂ := log_pos hs₁
  have hl : (11:ℝ) * 10^30 * (s:ℝ)^19 * w^4 * log s ≤ 2^(50*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    have h₃ := Real.log_le_sub_one_of_pos (show (0:ℝ)<11/10 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h₃
    linarith only [h,h₃,log_ten_bounds.2]
  linarith only [hl,show 0 ≤ (s:ℝ)^19 * w^4*log s by positivity]

theorem bezout_below {s m : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : (50:ℝ)*m*log 2 ≤ 19 * log s + 4 * log w + 74.15) :
    (tower m : ℝ) < bezoutCost s w := by
  have h₀ := bezout_one hs hw
  have h₁ := bezout_tower_one m
  rw [← log_lt_log_iff (zero_lt_one.trans h₁) (zero_lt_one.trans h₀),
    ← log_lt_log_iff (log_pos h₁) (log_pos h₀)]
  have hc := (bezout_range hs hw).1
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans h₀),
    ← Real.le_log_iff_exp_le (log_pos h₀)] at hc
  refine (bezout_tower_log hm).2.trans_le (le_trans ?_ hc)
  have hl := log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hs₁ : 1 < (s:ℝ) := by linarith only [hs]
  have hs₂ : 23 ≤ log s := by linarith only [hl,log_ten_bounds.1]
  have hu : (2:ℝ)^(50*m) ≤ (2^4 * 10^31) * (s:ℝ)^19 * w^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h,log_ten_bounds.1,Real.log_two_gt_d9]
  linarith only [hu, mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ (s:ℝ)^19 * w^4 by positivity),
    show 0 ≤ (s:ℝ)^19 * w^4 by positivity]


theorem bezout_below_large {s m : ℕ} {w : ℝ} (hs : (10:ℝ)^10 ≤ s) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (hs₂ : 160 ≤ log s) (h : (50:ℝ)*m*log 2 ≤ 19 * log s + 4 * log w + 75.98) :
    (tower m : ℝ) < bezoutCost s w := by
  have h₀ := bezout_one hs hw
  have h₁ := bezout_tower_one m
  rw [← log_lt_log_iff (zero_lt_one.trans h₁) (zero_lt_one.trans h₀),
    ← log_lt_log_iff (log_pos h₁) (log_pos h₀)]
  have hc := (bezout_range hs hw).1
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans h₀),
    ← Real.le_log_iff_exp_le (log_pos h₀)] at hc
  refine (bezout_tower_log hm).2.trans_le (le_trans ?_ hc)
  have hu : (2:ℝ)^(50*m) ≤ 10^33 * (s:ℝ)^19 * w^4 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h,log_ten_bounds.1]
  linarith only [hu, mul_le_mul_of_nonneg_left hs₂ (show 0 ≤ (s:ℝ)^19 * w^4 by positivity),
    show 0 ≤ (s:ℝ)^19 * w^4 by positivity]


theorem bezout_master {t w : ℝ} {m : ℕ} (ht : 23 ≤ t) (hw : 1 ≤ w) (hm : 1 ≤ m)
    (h : 19 * max (23026/1000) t + 4 * log w +
      log (max (23026/1000) t + 1/10000) + 71.50 ≤ (50:ℝ)*m*log 2) :
    bezoutCost (master t) w ≤ (tower m : ℝ) := by
  have hhi := master_upper ht
  have hp : 0 < log (master t) := by linarith only [ht, master_log t]
  apply bezout_fits (master_ge t) hw hm
  linarith only [h, hhi, log_le_log hp hhi]

#print axioms bezout_master
#print axioms bezout_below

end ABCHeight.Shift
