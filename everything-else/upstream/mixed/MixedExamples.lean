import MixedABC

/-! Endpoint indices for the clipped count with mixed discrepancies. -/

namespace ABCHeight.Joint

open ABCHeight.Shift
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

private lemma log_hi {x : ℝ} (a b : ℕ) (hx : 0 < x)
    (h : x ≤ 2^a * 10^b) : log x ≤ a*log 2 + b*log 10 := by
  have hh := log_le_log hx h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  exact hh

private lemma log_lo {x : ℝ} (a b : ℕ)
    (h : 2^a * 10^b ≤ x) : a*log 2 + b*log 10 ≤ log x := by
  have hh := log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  exact hh

theorem mixed_cost_22 : mixedCost (master 26.80) 145200 ≤ (tower 22:ℝ) := by
  apply mixed_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 1 5 (x := 145200) (by norm_num) (by norm_num)
  have hv := log_hi 2 1 (x := max (23026/1000) 26.80 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem mixed_gt_21 : (tower 21:ℝ) < mixedCost (master 26.80) 145200 := by
  apply mixed_below (master_ge _) (by norm_num) (by decide)
  have hl := log_lo 0 5 (x := 145200) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.1,master_log 26.80]

theorem mixed_11 (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 22:ℝ) ≤ log c) :
    10/11*log c < log (radical (a*b*c)) := by
  rw [show (10:ℝ)/11 = 1 - 1/11 by norm_num]
  apply mixed_main shared (by norm_num : (23:ℝ) ≤ 26.80) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (1200:ℝ)/(1/11)^2 = 145200 by norm_num]
  exact mixed_cost_22.trans hH

theorem mixed_cost_30 : mixedCost (master 39.60) 307200 ≤ (tower 30:ℝ) := by
  apply mixed_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 5 4 (x := 307200) (by norm_num) (by norm_num)
  have hv := log_hi 2 1 (x := max (23026/1000) 39.60 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem mixed_gt_29 : (tower 29:ℝ) < mixedCost (master 39.60) 307200 := by
  apply mixed_below (master_ge _) (by norm_num) (by decide)
  have hl := log_lo 1 5 (x := 307200) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.1,master_log 39.60]

theorem mixed_16 (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 30:ℝ) ≤ log c) :
    15/16*log c < log (radical (a*b*c)) := by
  rw [show (15:ℝ)/16 = 1 - 1/16 by norm_num]
  apply mixed_main shared (by norm_num : (23:ℝ) ≤ 39.60) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (1200:ℝ)/(1/16)^2 = 307200 by norm_num]
  exact mixed_cost_30.trans hH

theorem mixed_cost_112 : mixedCost (master 162.48) 4915200 ≤ (tower 112:ℝ) := by
  apply mixed_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 0 7 (x := 4915200) (by norm_num) (by norm_num)
  have hv := log_hi 1 2 (x := max (23026/1000) 162.48 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem mixed_gt_111 : (tower 111:ℝ) < mixedCost (master 162.48) 4915200 := by
  apply mixed_below_large (master_ge _) (by norm_num) (by decide)
    ((by norm_num : (160:ℝ) ≤ 162.48).trans (master_log 162.48))
  have hl := log_lo 2 6 (x := 4915200) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.1,master_log 162.48]

theorem mixed_64 (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 112:ℝ) ≤ log c) :
    63/64*log c < log (radical (a*b*c)) := by
  rw [show (63:ℝ)/64 = 1 - 1/64 by norm_num]
  apply mixed_main shared (by norm_num : (23:ℝ) ≤ 162.48) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (1200:ℝ)/(1/64)^2 = 4915200 by norm_num]
  exact mixed_cost_112.trans hH

theorem mixed_cost_221 : mixedCost (master 326.32) 19660800 ≤ (tower 221:ℝ) := by
  apply mixed_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 1 7 (x := 19660800) (by norm_num) (by norm_num)
  have hv := log_hi 2 2 (x := max (23026/1000) 326.32 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem mixed_gt_220 : (tower 220:ℝ) < mixedCost (master 326.32) 19660800 := by
  apply mixed_below (master_ge _) (by norm_num) (by decide)
  have hl := log_lo 4 6 (x := 19660800) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.1,master_log 326.32]

theorem mixed_128 (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 221:ℝ) ≤ log c) :
    127/128*log c < log (radical (a*b*c)) := by
  rw [show (127:ℝ)/128 = 1 - 1/128 by norm_num]
  apply mixed_main shared (by norm_num : (23:ℝ) ≤ 326.32) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (1200:ℝ)/(1/128)^2 = 19660800 by norm_num]
  exact mixed_cost_221.trans hH

theorem quartic_221_odd (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s) (ho : Odd r) (hp : Odd s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 221:ℝ) := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have he : s^8 < r^8 := Nat.pow_lt_pow_left hr (by decide)
  have ha : s^8 + (r^8-s^8) = r^8 := by omega
  have hc : Nat.Coprime (s^8) (r^8-s^8) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (cop.symm.pow_left 8).pow_right 8
  by_contra! hbig
  have hL : (tower 221:ℝ) ≤ log (r^8 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    exact hbig
  have hR := mixed_128 shared (pow_pos hs 8)
    (show 0 < r^8-s^8 by omega) ha hc hL
  have hpos : 0 < ((UniqueFactorizationMonoid.radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos _)
  have hc' := Real.log_le_log hpos ((odd_radical hs hr ho hp).trans
    (mul_le_mul_of_nonneg_left hex (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hr0] at hc'
  rw [Nat.radical_eq_prod_primeFactors] at hc'
  rw [Nat.cast_pow, Real.log_pow] at hR
  unfold OAI.NumberTheory.ABC.radical at hR
  simp only [Nat.cast_ofNat, id_eq] at hc' hR
  exact hR.not_ge (hc'.trans (by ring_nf; exact le_rfl))

theorem quartic_221 (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 221:ℝ) := by
  obtain ⟨hs,hr,cop,ho,hp,_⟩ := hrs
  exact quartic_221_odd shared hs hr cop ho hp hex

#print axioms mixed_11
#print axioms mixed_16
#print axioms mixed_64
#print axioms mixed_128
#print axioms quartic_221

end ABCHeight.Joint
