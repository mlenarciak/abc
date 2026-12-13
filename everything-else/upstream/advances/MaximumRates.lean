module
public import MaximumCurve
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import ShiftRates
import all ShiftRates
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Maximum

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

lemma harmonic_step (x : ℝ) (hx : 0 < x) :
    log (x+1) - log x + ((1/x)-(1/(x+1)))/2 ≤ 1/x := by
  have ht := self_le_sinh_iff.mpr (sub_nonneg.mpr (log_le_log hx (show x ≤ x+1 by linarith)))
  rw [sinh_eq,exp_sub,exp_log (by positivity),exp_log hx,neg_sub,exp_sub,exp_log hx,
    exp_log (by positivity)] at ht
  have he : ((x+1)/x-x/(x+1))/2+((1/x)-(1/(x+1)))/2=1/x := by
    field_simp
    ring
  exact (add_le_add ht le_rfl).trans he.le

lemma harmonic_refined (hs : 10000 ≤ s) : log s + 5768/10000 ≤ H s := by
  have ha (j : ℕ) (hj : 128 ≤ j) :
      log j + 573/1000 + (1/128-1/(j:ℝ))/2 ≤ H j := by
    induction j, hj using Nat.le_induction with
    | base =>
      simpa using Shift.harmonic_margin (show 128 ≤ 128 by decide)
    | succ j hj ih =>
      have he : H (j+1) = H j + 1/(j:ℝ) := by
        rw [H,H,sum_slots (j+1) (fun k => (k:ℝ)⁻¹),sum_slots j (fun k => (k:ℝ)⁻¹)]
        rw [show Ioo 0 (j+1) = Ico 1 (j+1) by ext; simp; omega,
          show Ioo 0 j = Ico 1 j by ext; simp; omega,sum_Ico_succ_top (by omega),one_div]
      rw [he,Nat.cast_succ]
      linarith only [ih,harmonic_step j (Nat.cast_pos.mpr (by omega))]
  have hs' : 10000 ≤ (s:ℝ) := by exact_mod_cast hs
  have hdiv : 1/(s:ℝ) ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num) hs'
  linarith only [ha s (by omega),hdiv]

lemma exp_floor (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1+x+x^2/2)^k ≤ exp (k*x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [quadratic_le_exp_of_nonneg hx]) _

lemma harmonic_upper (hs : 2 ≤ s) : H s ≤ log s + 582/1000 := by
  have ha : eulerMascheroniSeq' 128 ≤ 582/1000 := by
    unfold eulerMascheroniSeq'
    rw [ite_eq_right (by decide : (128:ℕ) ≠ 0),show ((128:ℕ):ℝ) = 2^7 by norm_num,log_pow]
    norm_num
    linarith only [log_two_gt_d9]
  have h := (eulerMascheroniSeq_lt_eulerMascheroniSeq' (s-1) 128).le.trans ha
  have hset : Icc 1 (s-1) = Ioo 0 s := by ext; simp; omega
  rw [eulerMascheroniSeq, harmonic_eq_sum_Icc, hset, ← Nat.cast_add_one,
    Nat.sub_add_cancel (by omega)] at h
  push_cast at h
  rw [H, sum_slots s (fun j => (j:ℝ)⁻¹)]
  linarith only [h]

end OAI.NumberTheory.ABC.Count.Maximum
