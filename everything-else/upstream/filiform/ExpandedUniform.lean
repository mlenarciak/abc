import ExpandedABC

/-! A closed index for every positive radical deficit. -/

namespace ABCHeight.Joint

open ABCHeight.Shift
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits

noncomputable def expandedIndex (η : ℝ) : ℕ :=
  max 13 ⌈1.034124 * (1/η) + 0.259686 * log (1/η) + 1.9025⌉₊

private lemma expanded_log_price :
    log (20/3) = log 2 + log 10 - log 3 := by
  rw [show (20:ℝ)=2*10 by norm_num,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]

private lemma bezout_log_256 :
    log 2.56 = 8*log 2 - 2*log 10 := by
  rw [show (2.56:ℝ)=2^8/10^2 by norm_num,
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  ring

private lemma bezout_length {d : ℝ} {m : ℕ} (hm : 13 ≤ m) (hd : 1 ≤ d)
    (hj : 1.034124*d + 0.259686*log d + 1.9025 ≤ m) :
    let t := max (23026/1000) (2.56*d-1.299)
    14 * t + 4*log ((20/3)*d^2) + log (t + 1/10000) + 75.59 ≤ (50:ℝ)*m*log 2 := by
  have hn := log_nonneg hd
  have hd' := zero_lt_one.trans_le hd
  have lo : (50:ℝ)*m*0.6931471803 ≤ (50:ℝ)*m*log 2 :=
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity)
  have he : log ((20/3)*d^2) = log 2 + log 10 - log 3 + 2*log d := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,expanded_log_price]
    push_cast
    ring
  dsimp only
  apply le_trans _ lo
  rw [he]
  rcases le_total (2.56*d-1.299) (23026/1000) with h|h
  · rw [max_eq_left h]
    have hl := log_le_log hd' (by linarith only [h] : d ≤ (10:ℝ))
    have hg := log_le_log (by norm_num : 0 < (23026:ℝ)/1000 + 1/10000)
      (by norm_num : (23026:ℝ)/1000 + 1/10000 ≤ 10^2)
    rw [Real.log_pow,Nat.cast_ofNat] at hg
    linarith only [hl,hg,Real.log_two_lt_d9,Real.log_three_gt_d9,log_ten_bounds.2,
      show (13:ℝ) ≤ m by exact_mod_cast hm]
  · rw [max_eq_right h]
    have ht : 0 < 2.56*d-1.299 + 1/10000 := by linarith only [h]
    have hg := log_le_log ht (by linarith only : 2.56*d-1.299 + 1/10000 ≤ 2.56*d)
    rw [Real.log_mul (by norm_num) hd'.ne',bezout_log_256] at hg
    linarith only [hj,hg,Real.log_two_lt_d9,Real.log_three_gt_d9,log_ten_bounds.2,hn,hd]

/-- Every positive defect, directly in terms of its reciprocal. -/
theorem every_expanded_index {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 13 ≤ m)
    (hj : 1.034124*(1/η) + 0.259686*log (1/η) + 1.9025 ≤ m)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) : (1-η)*log c < log (radical (a*b*c)) := by
  let e := min η (1/8)
  have he : 0 < e := lt_min hη (by norm_num)
  have he' : e ≤ 1/8 := min_le_right ..
  have hd : 1 ≤ 1/e := (le_div_iff₀ he).mpr (by linarith only [he'])
  have ht : 1.034124*(1/e) + 0.259686*log (1/e) + 1.9025 ≤ m := by
    rcases le_total η (1/8) with hu|hu
    · simpa only [e,min_eq_left hu] using hj
    · simp only [e,min_eq_right hu]
      rw [show (1:ℝ)/(1/8)=2^3 by norm_num,Real.log_pow,Nat.cast_ofNat]
      linarith only [show (13:ℝ) ≤ m by exact_mod_cast hm,Real.log_two_lt_d9]
  let t := max (23026/1000) (2.56*(1/e)-1.299)
  have hl : 23026/1000 ≤ t := le_max_left ..
  have hb' : 2.56 ≤ e*(t+1.299) := by
    have hu : 2.56*(1/e)-1.299 ≤ t := le_max_right ..
    rwa [sub_le_iff_le_add, ← div_eq_mul_one_div, div_le_iff₀ he, mul_comm _ e] at hu
  have hc : (20/3)/e^2 = (20/3)*(1/e)^2 := by ring
  have hi := bezout_length hm hd ht
  change 14*t + 4*log ((20/3)*(1/e)^2) + log (t + 1/10000) + 75.59 ≤ _ at hi
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (min_le_left η (1/8)) 1) (log_natCast_nonneg c)) ?_
  apply expanded_tower (by linarith only [hl] : 23 ≤ t) he he' hb' (by omega : 1 ≤ m) _ ha hb hadd cop hH
  rwa [max_eq_right hl,hc]

theorem every_expanded_defect (η : ℝ) (hη : 0 < η)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower (expandedIndex η):ℝ) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) :=
  every_expanded_index hη (le_max_left ..)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))) ha hb hadd cop hH

#print axioms every_expanded_defect
end ABCHeight.Joint
