import ChannelCost
import BenchmarkEffective

/-! Explicit bounds on the exact cost of the short digit schedule. -/

namespace ABCHeight.Shift

open Real ABCHeight.Digits TwoNorms.Benchmark

theorem log_ten_bounds : 2.30258 < log 10 ∧ log 10 < 2.30259 := by
  rw [Real.log_ten_eq]
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9,
    Real.log_five_lt_d9, Real.log_five_gt_d9]

theorem log_tower (m : ℕ) :
    log (log (tower m)) = 3 * ((2:ℝ)^(50*m) * log 2) + log (log 2) := by
  have h := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold tower
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) h.ne', Real.log_pow, Real.log_pow]
  push_cast
  rw [← pow_mul, mul_comm m 50]

/-- Convert the explicit height bounds on the digit schedule into log units. -/
theorem cost_range {s : ℕ} (hs : (10:ℝ)^10 ≤ s) :
    1 < cost s ∧ 10^41 * (s:ℝ)^48 ≤ log (log (cost s)) ∧
      log (log (cost s)) ≤ 145 * 10^30 * (s:ℝ)^54 := by
  have hc : 1 < cost s := (Real.one_lt_exp_iff.mpr (exp_pos _)).trans_le (cost_lower hs)
  rw [Real.le_log_iff_exp_le (log_pos hc), Real.le_log_iff_exp_le (zero_lt_one.trans hc),
    Real.log_le_iff_le_exp (log_pos hc), Real.log_le_iff_le_exp (zero_lt_one.trans hc)]
  refine ⟨hc, ?_, cost_upper hs⟩
  refine le_trans ?_ (logarithmic_cost hs).1
  apply exp_le_exp.mpr
  apply exp_le_exp.mpr
  have hl := log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  linarith only [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ log s by
    linarith only [hl,log_ten_bounds.1]) (pow_nonneg (Nat.cast_nonneg s) 48)]

private lemma tower_one (m : ℕ) : (1:ℝ) < tower m := by
  unfold tower
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact one_lt_pow₀ (by norm_num) (by positivity)

private lemma tower_log {m : ℕ} (hm : 1 ≤ m) :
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

theorem fits {s m : ℕ} (hs : (10:ℝ)^10 ≤ s) (hm : 1 ≤ m)
    (h : 54 * log s + 73.5 ≤ (50:ℝ)*m*log 2) :
    cost s ≤ (tower m : ℝ) := by
  have h₀ := (cost_range hs).1
  have h₁ := tower_one m
  rw [← log_le_log_iff (zero_lt_one.trans h₀) (zero_lt_one.trans h₁),
    ← log_le_log_iff (log_pos h₀) (log_pos h₁)]
  refine (cost_range hs).2.2.trans (le_trans ?_ (tower_log hm).1)
  have hs₁ : 0 < (s:ℝ) := by linarith only [hs]
  have hl : (10:ℝ)^31 * 8 * (s:ℝ)^54 ≤ 2^(50*m) := by
    rw [show (8:ℝ)=2^3 by norm_num,
      ← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, Real.log_two_lt_d9, log_ten_bounds.2]
  linarith only [hl, pow_nonneg hs₁.le 54]

theorem below {s m : ℕ} (hs : (10:ℝ)^10 ≤ s) (hm : 1 ≤ m)
    (h : (50:ℝ)*m*log 2 ≤ 48 * log s + 92) :
    (tower m : ℝ) < cost s := by
  have h₀ := (cost_range hs).1
  have h₁ := tower_one m
  rw [← log_lt_log_iff (zero_lt_one.trans h₁) (zero_lt_one.trans h₀),
    ← log_lt_log_iff (log_pos h₁) (log_pos h₀)]
  refine (tower_log hm).2.trans_le (le_trans ?_ (cost_range hs).2.1)
  have hs₁ : 0 < (s:ℝ) := by linarith only [hs]
  have hl : 2 * (2:ℝ)^(50*m) ≤ 10^40 * 5 * (s:ℝ)^48 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith only [h, Real.log_two_lt_d9, log_ten_bounds.1, Real.log_five_gt_d9]
  linarith only [hl, pow_nonneg hs₁.le 48]

/-- The ceiling and the transport floor are part of the stated height. -/
noncomputable def master (t : ℝ) : ℕ := max (10^10) ⌈exp t⌉₊

theorem master_ge (t : ℝ) : (10:ℝ)^10 ≤ master t := by
  exact_mod_cast (show 10^10 ≤ master t from le_max_left _ _)

theorem master_pos (t : ℝ) : 0 < (master t:ℝ) := by linarith [master_ge t]

theorem master_floor : master 23 = 10^10 := by
  unfold master
  rw [max_eq_left]
  rw [Nat.ceil_le, ← Real.le_log_iff_exp_le (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Nat.cast_ofNat]
  linarith [log_ten_bounds.1]

theorem master_log (t : ℝ) : t ≤ log (master t) := by
  rw [Real.le_log_iff_exp_le (master_pos t)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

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

theorem master_fits {t : ℝ} {m : ℕ} (ht : 23 ≤ t) (hm : 1 ≤ m)
    (h : 54 * max (23026/1000) t + 73.51 ≤ (50:ℝ)*m*log 2) :
    cost (master t) ≤ (tower m : ℝ) := by
  exact fits (master_ge t) hm (by linarith only [h,master_upper ht])

theorem floor_cost : cost (master 23) ≤ (tower 38 : ℝ) := by
  apply master_fits (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem cost_66 : cost (master 40.93) ≤ (tower 66 : ℝ) := by
  apply master_fits (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem cost_532 : cost (master 339.60) ≤ (tower 532 : ℝ) := by
  apply master_fits (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem floor_lower {s : ℕ} (hs : (10:ℝ)^10 ≤ s) :
    (tower 34 : ℝ) < cost s := by
  apply below hs (by decide)
  have hl := log_le_log (by positivity) hs
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  push_cast
  linarith only [hl, log_ten_bounds.1, Real.log_two_lt_d9]

#print axioms cost_range
#print axioms cost_66
#print axioms cost_532
#print axioms floor_lower

end ABCHeight.Shift
