import MixedABC

/-! A closed index for every positive radical deficit. -/

namespace ABCHeight.Joint

open ABCHeight.Shift
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits

noncomputable def mixedIndex (η : ℝ) : ℕ :=
  max 19 ⌈1.698918 * (1/η) + 0.259686 * log (1/η) + 1.85013⌉₊

private lemma mixed_log_1200 :
    log 1200 = 2*log 2 + log 3 + 2*log 10 := by
  rw [show (1200:ℝ)=2^2*3*10^2 by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma mixed_log_256 :
    log 2.56 = 8*log 2 - 2*log 10 := by
  rw [show (2.56:ℝ)=2^8/10^2 by norm_num,
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma mixed_length {d : ℝ} {m : ℕ} (hm : 19 ≤ m) (hd : 1 ≤ d)
    (hj : 1.698918*d + 0.259686*log d + 1.85013 ≤ m) :
    let t := max (23026/1000) (2.56*d-1.36)
    23 * t + 4*log (1200*d^2) + log (t + 1/10000) + 66.10 ≤ (50:ℝ)*m*log 2 := by
  have hn := log_nonneg hd
  have hd' := zero_lt_one.trans_le hd
  have lo : (50:ℝ)*m*0.6931471803 ≤ (50:ℝ)*m*log 2 :=
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity)
  have he : log (1200*d^2) = 2*log 2 + log 3 + 2*log 10 + 2*log d := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,mixed_log_1200]
    push_cast
    ring
  dsimp only
  apply le_trans _ lo
  rw [he]
  rcases le_total (2.56*d-1.36) (23026/1000) with h|h
  · rw [max_eq_left h]
    have hl := log_le_log hd' (by linarith only [h] : d ≤ (10:ℝ))
    have hg := log_le_log (by norm_num : 0 < (23026:ℝ)/1000 + 1/10000)
      (by norm_num : (23026:ℝ)/1000 + 1/10000 ≤ 10^2)
    rw [Real.log_pow,Nat.cast_ofNat] at hg
    linarith only [hl,hg,Real.log_two_lt_d9,Real.log_three_lt_d9,log_ten_bounds.2,
      show (19:ℝ) ≤ m by exact_mod_cast hm]
  · rw [max_eq_right h]
    have ht : 0 < 2.56*d-1.36 + 1/10000 := by linarith only [h]
    have hg := log_le_log ht (by linarith only : 2.56*d-1.36 + 1/10000 ≤ 2.56*d)
    rw [Real.log_mul (by norm_num) hd'.ne',mixed_log_256] at hg
    linarith only [hj,hg,Real.log_two_lt_d9,Real.log_three_lt_d9,log_ten_bounds.2,hn,hd]

/-- Every positive defect, directly in terms of its reciprocal. -/
theorem every_mixed_index (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 19 ≤ m)
    (hj : 1.698918*(1/η) + 0.259686*log (1/η) + 1.85013 ≤ m)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) : (1-η)*log c < log (radical (a*b*c)) := by
  let e := min η (1/8)
  have he : 0 < e := lt_min hη (by norm_num)
  have he' : e ≤ 1/8 := min_le_right ..
  have hd : 1 ≤ 1/e := (le_div_iff₀ he).mpr (by linarith only [he'])
  have ht : 1.698918*(1/e) + 0.259686*log (1/e) + 1.85013 ≤ m := by
    rcases le_total η (1/8) with hu|hu
    · simpa only [e,min_eq_left hu] using hj
    · simp only [e,min_eq_right hu]
      rw [show (1:ℝ)/(1/8)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
      linarith only [show (19:ℝ) ≤ m by exact_mod_cast hm,Real.log_two_lt_d9]
  let t := max (23026/1000) (2.56*(1/e)-1.36)
  have hl : 23026/1000 ≤ t := le_max_left ..
  have hb' : 2.56 ≤ e*(t+1.36) := by
    have hu : 2.56*(1/e)-1.36 ≤ t := le_max_right ..
    rwa [sub_le_iff_le_add, ← div_eq_mul_one_div, div_le_iff₀ he, mul_comm _ e] at hu
  have hc : 1200/e^2 = 1200*(1/e)^2 := by ring
  have hi := mixed_length hm hd ht
  change 23*t + 4*log (1200*(1/e)^2) + log (t + 1/10000) + 66.10 ≤ _ at hi
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left η (1/8)) 1) (log_natCast_nonneg c)) ?_
  apply mixed_tower shared (by linarith only [hl] : 23 ≤ t) he he' hb' (by omega : 1 ≤ m) _ ha hb hadd cop hH
  rwa [max_eq_right hl,hc]

theorem every_mixed_defect (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) (η : ℝ) (hη : 0 < η)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower (mixedIndex η):ℝ) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) :=
  every_mixed_index shared hη (le_max_left ..)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))) ha hb hadd cop hH

#print axioms every_mixed_defect
end ABCHeight.Joint
