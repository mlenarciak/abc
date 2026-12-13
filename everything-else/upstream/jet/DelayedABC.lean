import ShiftABC

/-! Tower indices for delayed transport.  The lower inequalities certify
minimality for these three specified costs, only. -/

namespace ABCHeight.Shift

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

private lemma delayed_tower_one (m : ℕ) : (1:ℝ) < tower m := by
  unfold tower
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact one_lt_pow₀ (by norm_num) (by positivity)

private lemma delayed_tower_log {m : ℕ} (hm : 1 ≤ m) :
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

theorem delayed_fits {s m : ℕ} (hs : (10:ℝ)^10 ≤ s) (hm : 1 ≤ m)
    (h : 48 * log s + log (log s) + 93 ≤ (50:ℝ)*m*log 2) :
    cost s ≤ (tower m : ℝ) := by
  have h₀ := (cost_range hs).1
  have h₁ := delayed_tower_one m
  rw [← log_le_log_iff (zero_lt_one.trans h₀) (zero_lt_one.trans h₁),
    ← log_le_log_iff (log_pos h₀) (log_pos h₁)]
  have hc := (logarithmic_cost hs).2
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans h₀),
    ← Real.log_le_iff_le_exp (log_pos h₀)] at hc
  refine hc.trans (le_trans ?_ (delayed_tower_log hm).1)
  have hs₁ : 1 < (s:ℝ) := by linarith only [hs]
  have hs₂ := log_pos hs₁
  have hl : (10:ℝ)^40 * 2 * (s:ℝ)^48 * log s ≤ 2^(50*m) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, Real.log_two_lt_d9, log_ten_bounds.2]
  linarith only [hl,show 0 ≤ (s:ℝ)^48*log s by positivity]

theorem delayed_below {s m : ℕ} (hs : (10:ℝ)^10 ≤ s) (hm : 1 ≤ m)
    (h : (50:ℝ)*m*log 2 ≤ 48 * log s + 94.4) :
    (tower m : ℝ) < cost s := by
  have h₀ := (cost_range hs).1
  have h₁ := delayed_tower_one m
  rw [← log_lt_log_iff (zero_lt_one.trans h₁) (zero_lt_one.trans h₀),
    ← log_lt_log_iff (log_pos h₁) (log_pos h₀)]
  have hc := (logarithmic_cost hs).1
  rw [← Real.le_log_iff_exp_le (zero_lt_one.trans h₀),
    ← Real.le_log_iff_exp_le (log_pos h₀)] at hc
  refine (delayed_tower_log hm).2.trans_le (le_trans ?_ hc)
  have hl := log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hs₁ : 1 < (s:ℝ) := by linarith only [hs]
  have hs₂ : 23 ≤ log s := by linarith only [hl,log_ten_bounds.1]
  have hu : (2:ℝ)^(50*m) ≤ 10^41 * (s:ℝ)^48 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, log_ten_bounds.1]
  linarith only [hu, mul_le_mul_of_nonneg_left hs₂ (pow_nonneg (Nat.cast_nonneg (α:=ℝ) s) 48),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) s) 48]

theorem delayed_master {t : ℝ} {m : ℕ} (ht : 23 ≤ t) (hm : 1 ≤ m)
    (h : 48 * max (23026/1000) t + log (max (23026/1000) t + 1/10000) + 93.01 ≤
      (50:ℝ)*m*log 2) :
    cost (master t) ≤ (tower m : ℝ) := by
  have hhi := master_upper ht
  have hp : 0 < log (master t) := by linarith only [ht, master_log t]
  apply delayed_fits (master_ge t) hm
  linarith only [h, hhi, log_le_log hp hhi]

private theorem delayed_small {t : ℝ} {m : ℕ} (ht : 23 ≤ t) (ht' : t ≤ 999) (hm : 1 ≤ m)
    (h : 48 * max (23026/1000) t + 100 ≤ (50:ℝ)*m*log 2) :
    cost (master t) ≤ (tower m : ℝ) := by
  apply delayed_master ht hm
  have hl : max (23026/1000) t ≤ 999 := max_le (by norm_num) ht'
  have hu := log_le_log
    (by have := le_max_right ((23026:ℝ)/1000) t; linarith : 0 < max (23026/1000) t + 1/10000)
    (by linarith only [hl] : max (23026/1000) t + 1/10000 ≤ (10:ℝ)^3)
  rw [Real.log_pow, Nat.cast_ofNat] at hu
  linarith only [h,hu,log_ten_bounds.2]

theorem cost_35 : cost (master 23) ≤ (tower 35 : ℝ) := by
  apply delayed_small (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem cost_gt_34 : (tower 34:ℝ) < cost (master 23) := by
  exact floor_lower (master_ge _)

theorem cost_60 : cost (master 40.93) ≤ (tower 60 : ℝ) := by
  apply delayed_small (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem cost_gt_59 : (tower 59:ℝ) < cost (master 40.93) := by
  apply delayed_below (master_ge _) (by decide)
  norm_num
  linarith only [Real.log_two_lt_d9,master_log 40.93]

theorem cost_474 : cost (master 339.60) ≤ (tower 474 : ℝ) := by
  apply delayed_small (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem cost_gt_473 : (tower 473:ℝ) < cost (master 339.60) := by
  apply delayed_below (master_ge _) (by decide)
  norm_num
  linarith only [Real.log_two_lt_d9,master_log 339.60]

theorem eighth_35 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 35:ℝ) ≤ log c) :
    7/8*log c < log (radical (a*b*c)) := by
  rw [show (7:ℝ)/8 = 1 - 1/8 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 23) (by norm_num) (by norm_num)
    ha hb hadd cop (cost_35.trans hH)

theorem sixteenth_60 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 60:ℝ) ≤ log c) :
    15/16*log c < log (radical (a*b*c)) := by
  rw [show (15:ℝ)/16 = 1 - 1/16 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 40.93) (by norm_num) (by norm_num)
    ha hb hadd cop (cost_60.trans hH)


theorem quartic_474 {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 474:ℝ) :=
  (weighted (by norm_num : (23:ℝ) ≤ 339.60) (by norm_num) (by norm_num)
    hrs hex).trans_le cost_474

#print axioms delayed_master
#print axioms eighth_35
#print axioms sixteenth_60
#print axioms delayed_below
#print axioms quartic_474

end ABCHeight.Shift
