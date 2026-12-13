module
public import ReverseLaw
public import MaximumRates
import all MaximumRates
import all MaximumLaw
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

open OAI.NumberTheory.ABC.Count.Maximum

lemma rate_decay : exp (-(190/1000)) ≤ 82697/100000 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := exp_floor (190/16000) (by norm_num) 16
  rw [show (↑(16:ℕ):ℝ)*(190/16000) = 190/1000 by norm_num] at h
  linarith only [h]

lemma base_decay : exp (-(15068/10000)) ≤ 22166/100000 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := exp_floor (15068/640000) (by norm_num) 64
  rw [show (↑(64:ℕ):ℝ)*(15068/640000) = 15068/10000 by norm_num] at h
  linarith only [h]

lemma log_decay : -log (1 - 82697/100000) ≤ 17544/10000 := by
  rw [← log_inv, log_le_iff_le_exp (by norm_num)]
  have h := exp_floor (17544/1280000) (by norm_num) 128
  rw [show (↑(128:ℕ):ℝ)*(17544/1280000) = 17544/10000 by norm_num] at h
  linarith only [h]

lemma linear_sum (J : ℕ) :
    ∑ e ∈ Icc 1 J, (82697/100000:ℝ)^e / e ≤ 17544/10000 := by
  let f (n : ℕ) := (82697/100000:ℝ)^(n+1)/(n+1)
  have ht := sum_le_hasSum (range J) (fun n _ => show 0 ≤ f n by unfold f; positivity)
    (hasSum_pow_div_log_of_abs_lt_one (x:=82697/100000) (by norm_num))
  refine le_trans ?_ (ht.trans log_decay)
  apply le_of_eq
  refine sum_bij' (fun e _ => e-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_
  · intro e he; rw [mem_Icc] at he; rw [mem_range]; omega
  · intro n hn; rw [mem_range] at hn; rw [mem_Icc]; omega
  · intro e he; rw [mem_Icc] at he; omega
  · intros; omega
  · intro e he
    unfold f
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (by have := (mem_Icc.mp he).1; omega)]

lemma square_sum {J : ℕ} (hJ : 16 ≤ J) :
    1146/1000 ≤ ∑ e ∈ Icc 1 J, ((82697/100000:ℝ)^e)^2 / e := by
  refine le_trans (b := ∑ e ∈ Icc 1 (16:ℕ), ((82697/100000:ℝ)^e)^2 / e) ?_
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hJ) (fun _ _ _ => by positivity))
  rw [show Icc 1 16 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}:Finset ℕ) by decide]
  norm_num [Finset.sum_insert]

lemma curve_sum {J : ℕ} (hJ : 16 ≤ J) :
    ∑ e ∈ Icc 1 J, curve (22166/100000*(82697/100000)^e) / e ≤ 37575/100000 := by
  have he (e : ℕ) : curve (22166/100000*(82697/100000)^e)/e =
      22166/100000*((82697/100000:ℝ)^e/e) -
        7/30*(22166/100000)^2*(((82697/100000:ℝ)^e)^2/e) := by
    unfold curve
    ring
  simp only [he,sum_sub_distrib,← mul_sum]
  linarith only [linear_sum J,square_sum hJ]

variable {E : ℝ}

lemma call2 (hp : 0 < p) (hR : 0 < R) (hE : R ≤ E)
    (hs : 10000 ≤ s) (hRH : R * H s = D/2 - 2.21*E) (e : ℕ) (he : 0 < e) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      max (weight (xWt p) x - D/2 + 1280/1000*E - 190/1000*E*e) 0 ≤
      ∑ x ∈ Iic (box s D), mass (energy p) R x *
        (E*curve (22166/100000*(82697/100000)^e)) := by
  let A := R*H s+930/1000*E+190/1000*E*e
  have hz : s*exp (-A/R) ≤ 22166/100000*(82697/100000)^e := by
    have hh : log s + (-A/R) ≤ -(15068/10000) + e * (-(190/1000)) := by
      unfold A
      rw [← le_sub_iff_add_le',div_le_iff₀ hR]
      linarith only [hE, mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α:=ℝ) e),
        mul_le_mul_of_nonneg_left (harmonic_refined hs) hR.le]
    have hm := Real.exp_le_exp.mpr hh
    rw [exp_add,exp_log (Nat.cast_pos.mpr (by omega : 0 < s)),exp_add,exp_nat_mul] at hm
    exact hm.trans (mul_le_mul base_decay (pow_le_pow_left₀ (exp_pos _).le rate_decay _)
      (by positivity) (by norm_num))
  have hz' : 22166/100000*(82697/100000:ℝ)^e ≤ 19/100 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 82697/100000)
      (by norm_num : (82697:ℝ)/100000 ≤ 1) (show 1 ≤ e from he)
    linarith only [hh]
  refine le_trans ?_ ((calls2 (D:=D) hp hR hs A (hz.trans hz')).trans ?_)
  · refine sum_le_sum fun x _ => ?_
    unfold A
    rw [hRH]
    apply le_of_eq
    congr 2
    ring
  · refine sum_le_sum fun x _ => ?_
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hc : 0 ≤ curve (s*exp (-A/R)) := by
      simpa only [curve,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using
        mono_curve (show 0 ≤ s*exp (-A/R) by positivity) (hz.trans (hz'.trans (by norm_num)))
    exact mul_le_mul hE (mono_curve hz (hz'.trans (by norm_num))) hc (hR.le.trans hE)

end OAI.NumberTheory.ABC.Count.Joint
