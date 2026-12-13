import BezoutABC

/-! Endpoint indices for the clipped count with Bézout labels. -/

namespace ABCHeight.Joint

open ABCHeight.Shift
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

private lemma log_hi {x : ℝ} (a b : ℕ) (hx : 0 < x)
    (h : x ≤ 2^a * 10^b) : log x ≤ a*log 2 + b*log 10 := by
  have hh := log_le_log hx h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  exact hh

private lemma log_lo {x : ℝ} (a : ℕ)
    (h : 2^a * 3 ≤ x) : a*log 2 + log 3 ≤ log x := by
  have hh := log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hh
  exact hh

theorem bezout_cost_17 : bezoutCost (master 24.301) 76800 ≤ (tower 17:ℝ) := by
  apply bezout_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 0 5 (x := 76800) (by norm_num) (by norm_num)
  have hv := log_hi 2 1 (x := max (23026/1000) 24.301 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem bezout_gt_16 : (tower 16:ℝ) < bezoutCost (master 24.301) 76800 := by
  apply bezout_below (master_ge _) (by norm_num) (by decide)
  have hl := log_lo 14 (x := 76800) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,master_log 24.301]

theorem bezout_10 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 17:ℝ) ≤ log c) :
    9/10*log c < log (radical (a*b*c)) := by
  rw [show (9:ℝ)/10 = 1 - 1/10 by norm_num]
  apply bezout_main (by norm_num : (23:ℝ) ≤ 24.301) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (768:ℝ)/(1/10)^2 = 76800 by norm_num]
  exact bezout_cost_17.trans hH

theorem bezout_cost_19 : bezoutCost (master 26.861) 92928 ≤ (tower 19:ℝ) := by
  apply bezout_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 0 5 (x := 92928) (by norm_num) (by norm_num)
  have hv := log_hi 2 1 (x := max (23026/1000) 26.861 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem bezout_gt_18 : (tower 18:ℝ) < bezoutCost (master 26.861) 92928 := by
  apply bezout_below (master_ge _) (by norm_num) (by decide)
  have hl := log_lo 14 (x := 92928) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,master_log 26.861]

theorem bezout_11 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 19:ℝ) ≤ log c) :
    10/11*log c < log (radical (a*b*c)) := by
  rw [show (10:ℝ)/11 = 1 - 1/11 by norm_num]
  apply bezout_main (by norm_num : (23:ℝ) ≤ 26.861) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (768:ℝ)/(1/11)^2 = 92928 by norm_num]
  exact bezout_cost_19.trans hH

theorem bezout_cost_26 : bezoutCost (master 39.661) 196608 ≤ (tower 26:ℝ) := by
  apply bezout_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 1 5 (x := 196608) (by norm_num) (by norm_num)
  have hv := log_hi 2 1 (x := max (23026/1000) 39.661 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem bezout_gt_25 : (tower 25:ℝ) < bezoutCost (master 39.661) 196608 := by
  apply bezout_below (master_ge _) (by norm_num) (by decide)
  have hl := log_lo 16 (x := 196608) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,master_log 39.661]

theorem bezout_16 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 26:ℝ) ≤ log c) :
    15/16*log c < log (radical (a*b*c)) := by
  rw [show (15:ℝ)/16 = 1 - 1/16 by norm_num]
  apply bezout_main (by norm_num : (23:ℝ) ≤ 39.661) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (768:ℝ)/(1/16)^2 = 196608 by norm_num]
  exact bezout_cost_26.trans hH

theorem bezout_cost_94 : bezoutCost (master 162.541) 3145728 ≤ (tower 94:ℝ) := by
  apply bezout_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 2 6 (x := 3145728) (by norm_num) (by norm_num)
  have hv := log_hi 1 2 (x := max (23026/1000) 162.541 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem bezout_gt_93 : (tower 93:ℝ) < bezoutCost (master 162.541) 3145728 := by
  apply bezout_below_large (master_ge _) (by norm_num) (by decide)
    ((by norm_num : (160:ℝ) ≤ 162.541).trans (master_log 162.541))
  have hl := log_lo 20 (x := 3145728) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,master_log 162.541]

theorem bezout_64 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 94:ℝ) ≤ log c) :
    63/64*log c < log (radical (a*b*c)) := by
  rw [show (63:ℝ)/64 = 1 - 1/64 by norm_num]
  apply bezout_main (by norm_num : (23:ℝ) ≤ 162.541) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (768:ℝ)/(1/64)^2 = 3145728 by norm_num]
  exact bezout_cost_94.trans hH

theorem bezout_cost_146 : bezoutCost (master 257.261) 7834368 ≤ (tower 146:ℝ) := by
  apply bezout_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 0 7 (x := 7834368) (by norm_num) (by norm_num)
  have hv := log_hi 2 2 (x := max (23026/1000) 257.261 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem bezout_gt_145 : (tower 145:ℝ) < bezoutCost (master 257.261) 7834368 := by
  apply bezout_below_large (master_ge _) (by norm_num) (by decide)
    ((by norm_num : (160:ℝ) ≤ 257.261).trans (master_log 257.261))
  have hl := log_lo 21 (x := 7834368) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,master_log 257.261]

theorem bezout_101 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 146:ℝ) ≤ log c) :
    100/101*log c < log (radical (a*b*c)) := by
  rw [show (100:ℝ)/101 = 1 - 1/101 by norm_num]
  apply bezout_main (by norm_num : (23:ℝ) ≤ 257.261) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (768:ℝ)/(1/101)^2 = 7834368 by norm_num]
  exact bezout_cost_146.trans hH

theorem bezout_cost_184 : bezoutCost (master 326.381) 12582912 ≤ (tower 184:ℝ) := by
  apply bezout_master (by norm_num) (by norm_num) (by decide)
  have hu := log_hi 1 7 (x := 12582912) (by norm_num) (by norm_num)
  have hv := log_hi 2 2 (x := max (23026/1000) 326.381 + 1/10000) (by norm_num) (by norm_num)
  norm_num at hu hv ⊢
  linarith only [hu,hv,Real.log_two_gt_d9,Real.log_two_lt_d9,log_ten_bounds.2]

theorem bezout_gt_183 : (tower 183:ℝ) < bezoutCost (master 326.381) 12582912 := by
  apply bezout_below_large (master_ge _) (by norm_num) (by decide)
    ((by norm_num : (160:ℝ) ≤ 326.381).trans (master_log 326.381))
  have hl := log_lo 22 (x := 12582912) (by norm_num)
  norm_num at hl ⊢
  linarith only [hl,Real.log_two_gt_d9,Real.log_two_lt_d9,Real.log_three_gt_d9,master_log 326.381]

theorem bezout_128 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 184:ℝ) ≤ log c) :
    127/128*log c < log (radical (a*b*c)) := by
  rw [show (127:ℝ)/128 = 1 - 1/128 by norm_num]
  apply bezout_main (by norm_num : (23:ℝ) ≤ 326.381) (by norm_num) (by norm_num) (by norm_num)
    ha hb hadd cop
  rw [show (768:ℝ)/(1/128)^2 = 12582912 by norm_num]
  exact bezout_cost_184.trans hH

theorem quartic_184_odd {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s) (ho : Odd r) (hp : Odd s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 184:ℝ) := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have he : s^8 < r^8 := Nat.pow_lt_pow_left hr (by decide)
  have ha : s^8 + (r^8-s^8) = r^8 := by omega
  have hc : Nat.Coprime (s^8) (r^8-s^8) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (cop.symm.pow_left 8).pow_right 8
  by_contra! hbig
  have hL : (tower 184:ℝ) ≤ log (r^8 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    exact hbig
  have hR := bezout_128 (pow_pos hs 8)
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

theorem quartic_184 {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 184:ℝ) := by
  obtain ⟨hs,hr,cop,ho,hp,_⟩ := hrs
  exact quartic_184_odd hs hr cop ho hp hex

#print axioms bezout_10
#print axioms bezout_11
#print axioms bezout_16
#print axioms bezout_64
#print axioms bezout_101
#print axioms bezout_128
#print axioms quartic_184

end ABCHeight.Joint
