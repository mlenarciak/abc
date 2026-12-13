import DigitParameters
import MasterLength

/-! Explicit comparison for the revised counting and transport schedule.
Writing the inner tower index as m, it suffices to have
59 log s + log (10^9) ≤ 50 m log 2. -/
namespace ABCHeight.Digits
open Real TwoNorms.Benchmark ABCHeight.Powers

private theorem raw_compare {k : ℕ} (hk : 0 < (k : ℝ)) (m : ℕ) :
    exp (1000 * (k : ℝ)^7) ≤ (tower m : ℝ) ↔
      log 1000 + 7*log k ≤ 3 * ((2:ℝ)^(50*m) * log 2) + log (log 2) := by
  have lower : (1:ℝ) < tower m := by
    unfold tower
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  have hlo : 1 < exp (1000 * (k : ℝ)^7) := by rw [Real.one_lt_exp_iff]; positivity
  rw [← log_tower, ← Real.log_le_log_iff (exp_pos _) (zero_lt_one.trans lower),
    ← Real.log_le_log_iff (log_pos hlo) (log_pos lower), log_exp,
    Real.log_mul (by norm_num : (1000:ℝ) ≠ 0) (by positivity), Real.log_pow, Nat.cast_ofNat]

private theorem fits_tower7 {k m : ℕ} (hk : 0 < (k : ℝ)) {Y : ℝ} (hY : 10 ≤ Y)
    (hu : log k ≤ Y) (hm : 8*Y ≤ (2:ℝ)^(50*m)) :
    exp (1000 * (k : ℝ)^7) ≤ (tower m : ℝ) := by
  have hl : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have he : -1 ≤ log (log 2) := by
    have := Real.log_le_log (by norm_num) hl
    rw [Real.log_div (by norm_num) (by norm_num), log_one] at this
    linarith [Real.log_two_lt_d9]
  have hs : log 1000 ≤ 10 := by
    rw [show (1000:ℝ)=10^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
    linarith [log_ten_bounds.2]
  apply (raw_compare hk m).mpr
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ (2:ℝ)^(50*m) by positivity),
    hm,hY,he,hs,
    hu]

private theorem below_tower_cost7 {k m : ℕ} (hk : 0 < (k : ℝ)) (hm : (2:ℝ)^(50*m) ≤ log k) :
    (tower m : ℝ) < exp (1000 * (k:ℝ)^7) := by
  have h2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 := Real.log_nonpos log2pos.le h2
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 1000)
  by_contra! hh
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2:ℝ)^(50*m) by positivity)
  linarith only [h3,h4,h5,hm,(raw_compare hk m).mp hh,
    (show 0 ≤ (2:ℝ)^(50*m) by positivity)]

theorem digits_pos (s : ℕ) : 0 < (digits s : ℝ) := by unfold digits; positivity

theorem digits_range (s : ℕ) :
    exponent s ≤ log (digits s) ∧ log (digits s) ≤ exponent s + 1 := by
  let L := exponent s/log 2
  have hn : 0 ≤ exponent (s:ℝ) := by unfold exponent; positivity
  have h : log (digits s) = (⌈L⌉₊ : ℝ) * log 2 := by
    unfold digits
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [h]
  refine ⟨(div_le_iff₀ log2pos).mp (Nat.le_ceil L), ?_⟩
  have ub : (⌈L⌉₊:ℝ) ≤ L + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hn log2pos.le)).le
  apply (mul_le_mul_of_nonneg_right ub log2pos.le).trans
  rw [add_mul, one_mul, show L * log 2 = exponent s from div_mul_cancel₀ _ log2pos.ne']
  linarith [Real.log_two_lt_d9]

theorem fits {s m : ℕ} (hs : (10:ℝ)^10 ≤ s)
    (h : 59 * log s + 2073/100 ≤ (50:ℝ)*m*log 2) :
    cost s ≤ (tower m : ℝ) := by
  have h0 : 0 < (s:ℝ) := by linarith
  have h1 : 1 ≤ (s:ℝ) := by linarith
  have he : 10 ≤ exponent (s:ℝ) + 1 := by
    unfold exponent
    linarith only [one_le_pow₀ (n := 59) h1,show 0 ≤ (s:ℝ)^58 by positivity]
  apply fits_tower7 (digits_pos s) he (digits_range s).2
  calc
    _ ≤ 10^9*(s:ℝ)^59 := by
      unfold exponent
      have ha := mul_le_mul_of_nonneg_left hs (show 0 ≤ (s:ℝ)^58 by positivity)
      rw [← pow_succ, show 58+1=59 from rfl] at ha
      linarith only [ha, one_le_pow₀ (n := 58) h1]
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      linarith only [h, log_ten_bounds.2]

theorem floor_minimum {s : ℕ} (hs : (10:ℝ)^10 ≤ s) :
    (tower 39 : ℝ) < cost s := by
  apply below_tower_cost7 (digits_pos s)
  apply le_trans _ (digits_range s).1
  calc
    _ ≤ ((10:ℝ)^10)^59 := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      linarith only [log_ten_bounds.1, Real.log_two_lt_d9]
    _ ≤ (s:ℝ)^59 := pow_le_pow_left₀ (by positivity) hs _
    _ ≤ exponent s := by
      unfold exponent
      linarith only [show 0 ≤ (s:ℝ)^58 by positivity, show 0 ≤ (s:ℝ)^59 by positivity]

theorem floor_cost : cost (10^10) ≤ (tower 40 : ℝ) := by
  apply fits (by norm_num)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  linarith only [log_ten_bounds.2,Real.log_two_gt_d9]

theorem master_upper {t : ℝ} (ht : 23 ≤ t) :
    log (master t) ≤ max (23026/1000) t + 1/10000 := by
  rw [Real.log_le_iff_le_exp (master_pos t)]
  unfold master
  rw [Nat.cast_max, max_le_iff]
  constructor
  · rw [← Real.log_le_iff_le_exp (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    linarith only [le_max_left ((23026:ℝ)/1000) t,log_ten_bounds.2]
  · have h : 10000 ≤ exp t := by
      rw [← Real.log_le_iff_le_exp (by norm_num), show (10000:ℝ)=10^4 by norm_num,
        Real.log_pow, Nat.cast_ofNat]
      linarith only [ht,log_ten_bounds.2]
    apply le_trans (Nat.ceil_lt_add_one (exp_pos t).le).le
    apply le_trans _ (Real.exp_le_exp.mpr (add_le_add (le_max_right _ t) le_rfl))
    rw [exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos t).le)
    linarith only [h]

theorem master_fits {t : ℝ} {m : ℕ} (ht : 23 ≤ t)
    (h : 59 * max (23026/1000) t + 2074/100 ≤ (50:ℝ)*m*log 2) :
    cost (master t) ≤ (tower m : ℝ) := by
  exact fits (master_ge t) (by linarith only [h,master_upper ht])

theorem cost_331 : cost (master (331/10)) ≤ (tower 57 : ℝ) := by
  apply master_fits (by norm_num)
  norm_num
  linarith [Real.log_two_gt_d9]

theorem cost_quartic : cost (master (6969/20)) ≤ (tower 594 : ℝ) := by
  apply master_fits (by norm_num)
  norm_num
  linarith [Real.log_two_gt_d9]

#print axioms floor_minimum
#print axioms floor_cost
#print axioms cost_331
#print axioms cost_quartic
end ABCHeight.Digits
