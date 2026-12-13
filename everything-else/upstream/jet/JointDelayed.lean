import JointThreshold
import DelayedABC

/-! Composition of the delayed transport with the clipped count.
The lower estimates refer solely to the selected cost function. -/

namespace ABCHeight.Joint

open ABCHeight.Shift
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

theorem delayed_cost {t : ℝ} {m : ℕ} (ht : 23 ≤ t) (ht' : t ≤ 999) (hm : 1 ≤ m)
    (h : 48 * max (23026/1000) t + 100 ≤ (50:ℝ)*m*log 2) :
    cost (master t) ≤ (tower m : ℝ) := by
  apply delayed_master ht hm
  have hl : max (23026/1000) t ≤ 999 := max_le (by norm_num) ht'
  have hu := log_le_log
    (by have := le_max_right ((23026:ℝ)/1000) t; linarith : 0 < max (23026/1000) t + 1/10000)
    (by linarith only [hl] : max (23026/1000) t + 1/10000 ≤ (10:ℝ)^3)
  rw [Real.log_pow, Nat.cast_ofNat] at hu
  linarith only [h,hu,log_ten_bounds.2]

theorem delayed {t η : ℝ} {m : ℕ} (ht : 23 ≤ t) (hη : 0 < η) (h : 2.56 ≤ η*(t+1.5067))
    (hm : 1 ≤ m)
    (hj : 48 * max (23026/1000) t + log (max (23026/1000) t + 1/10000) + 93.01 ≤
      (50:ℝ)*m*log 2)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) : (1-η)*log c < log (radical (a*b*c)) :=
  main ht hη h ha hb hadd cop ((delayed_master ht hm hj).trans hH)

theorem delayed_cost_40 : cost (master 26.6533) ≤ (tower 40:ℝ) := by
  apply delayed_cost (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem delayed_gt_39 : (tower 39:ℝ) < cost (master 26.6533) := by
  apply delayed_below (master_ge _) (by decide)
  norm_num
  linarith only [Real.log_two_lt_d9,master_log 26.6533]

theorem delayed_11 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 40:ℝ) ≤ log c) :
    10/11*log c < log (radical (a*b*c)) := by
  rw [show (10:ℝ)/11 = 1 - 1/11 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 26.6533) (by norm_num) (by norm_num)
    ha hb hadd cop (delayed_cost_40.trans hH)

theorem delayed_cost_58 : cost (master 39.4533) ≤ (tower 58:ℝ) := by
  apply delayed_cost (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem delayed_gt_57 : (tower 57:ℝ) < cost (master 39.4533) := by
  apply delayed_below (master_ge _) (by decide)
  norm_num
  linarith only [Real.log_two_lt_d9,master_log 39.4533]

theorem delayed_16 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 58:ℝ) ≤ log c) :
    15/16*log c < log (radical (a*b*c)) := by
  rw [show (15:ℝ)/16 = 1 - 1/16 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 39.4533) (by norm_num) (by norm_num)
    ha hb hadd cop (delayed_cost_58.trans hH)

theorem delayed_cost_228 : cost (master 162.3333) ≤ (tower 228:ℝ) := by
  apply delayed_cost (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem delayed_gt_227 : (tower 227:ℝ) < cost (master 162.3333) := by
  apply delayed_below (master_ge _) (by decide)
  norm_num
  linarith only [Real.log_two_lt_d9,master_log 162.3333]

theorem delayed_64 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 228:ℝ) ≤ log c) :
    63/64*log c < log (radical (a*b*c)) := by
  rw [show (63:ℝ)/64 = 1 - 1/64 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 162.3333) (by norm_num) (by norm_num)
    ha hb hadd cop (delayed_cost_228.trans hH)

theorem delayed_cost_455 : cost (master 326.1733) ≤ (tower 455:ℝ) := by
  apply delayed_cost (by norm_num) (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem delayed_gt_454 : (tower 454:ℝ) < cost (master 326.1733) := by
  apply delayed_below (master_ge _) (by decide)
  norm_num
  linarith only [Real.log_two_lt_d9,master_log 326.1733]

theorem delayed_128 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 455:ℝ) ≤ log c) :
    127/128*log c < log (radical (a*b*c)) := by
  rw [show (127:ℝ)/128 = 1 - 1/128 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 326.1733) (by norm_num) (by norm_num)
    ha hb hadd cop (delayed_cost_455.trans hH)

theorem quartic_455 {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 455:ℝ) :=
  (weighted (by norm_num : (23:ℝ) ≤ 326.1733) (by norm_num) (by norm_num)
    hrs hex).trans_le delayed_cost_455

#print axioms delayed
#print axioms delayed_11
#print axioms delayed_16
#print axioms delayed_64
#print axioms delayed_128
#print axioms quartic_455

end ABCHeight.Joint
