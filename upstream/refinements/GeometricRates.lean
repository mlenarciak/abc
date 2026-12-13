module

/- Explicit real constants for the exponential stop-loss estimate. -/

public import GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Tilt Finset Real

variable {s : ℕ} {R E : ℝ}

lemma harmonic_margin (hs : 64 ≤ s) : log s + 568/1000 ≤ H s := by
  have ha : 568/1000 ≤ eulerMascheroniSeq 63 := by
    unfold eulerMascheroniSeq
    rw [show (63:ℕ)+1 = (2:ℝ)^6 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have h := ha.trans (strictMono_eulerMascheroniSeq.monotone (show 63 ≤ s-1 by omega))
  have hset : Icc 1 (s-1) = Ioo 0 s := by ext; simp; omega
  rw [eulerMascheroniSeq, harmonic_eq_sum_Icc, hset, ← Nat.cast_add_one,
    Nat.sub_add_cancel (by omega)] at h
  push_cast at h
  rw [H, sum_slots s (fun j => (j:ℝ)⁻¹)]
  linarith only [h]

lemma exp_floor (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    (1+x+x^2/2)^k ≤ exp (k*x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [quadratic_le_exp_of_nonneg hx]) _

lemma factor_H (hs : 64 ≤ s) : (s:ℝ) * exp (-H s) ≤ 568/1000 := by
  have hx : exp (-(568/1000)) ≤ 568/1000 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := exp_floor (142/1000) (by norm_num) 4
    rw [show (↑(4:ℕ):ℝ)*(142/1000) = 568/1000 by norm_num] at h
    linarith only [h]
  have he : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [← exp_log he, ← exp_add]
  exact (exp_le_exp.mpr (show log s + -H s ≤ -(568/1000) by
    linarith only [harmonic_margin hs])).trans hx

lemma exp_rate : exp (-(11/125)) ≤ 229/250 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 11/125)]

lemma geometric_tail (J : ℕ) :
    ∑ e ∈ Icc 2 J, (229/250:ℝ)^e / e ≤ 391/250 := by
  have hlog : -log (1 - 229/250) ≤ 62/25 := by
    rw [← log_inv, log_le_iff_le_exp (by norm_num)]
    have h : (2.718:ℝ)^2 * (1+0.12+0.12^2/2)^4 ≤ exp (62/25) := by
      have hh := mul_le_mul
        (pow_le_pow_left₀ (by norm_num) (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 2)
        (exp_floor 0.12 (by norm_num) 4) (by norm_num) (by positivity)
      rw [← exp_nat_mul, ← exp_add, show (↑(2:ℕ):ℝ)*1 + ↑(4:ℕ)*0.12 = 62/25 by norm_num] at hh
      exact hh
    exact (by norm_num : ((1-229/250:ℝ))⁻¹ ≤ (2.718:ℝ)^2 * (1+0.12+0.12^2/2)^4).trans h
  let f (n : ℕ) := (229/250:ℝ)^(n+1)/(n+1)
  have ht := sum_le_hasSum ({0} ∪ Icc 1 (J-1)) (fun n _ => show 0 ≤ f n by unfold f; positivity)
    (hasSum_pow_div_log_of_abs_lt_one (x:=229/250) (by norm_num))
  rw [sum_union (by simp), sum_singleton] at ht
  have he : ∑ e ∈ Icc 2 J, (229/250:ℝ)^e / e = ∑ n ∈ Icc 1 (J-1), f n := by
    refine sum_bij' (fun e _ => e-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_
    · intro e he; rw [mem_Icc] at *; omega
    · intro n hn; rw [mem_Icc] at *; omega
    · intro e he; rw [mem_Icc] at he; omega
    · intros; omega
    · intro e he
      unfold f
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by have := (mem_Icc.mp he).1; omega)]
  have h0 : f 0 = 229/250 := by norm_num [f]
  rw [he]
  linarith only [ht, h0, hlog]

lemma one_factor (hs : 64 ≤ s) (hR : 0 < R) (hE : R ≤ E) :
    s * R * exp (-(R*H s+E)/R) ≤ 21/100 * E := by
  have he : -(R*H s+E)/R ≤ -H s + -1 := by rw [div_le_iff₀ hR]; linarith only [hE]
  have h := mul_le_mul (factor_H hs)
    (show exp (-1) ≤ 368/1000 by linarith only [exp_neg_one_lt_d9]) (exp_pos _).le (by norm_num)
  calc
    _ ≤ s * R * exp (-H s + -1) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
    _ ≤ 21/100 * R := by rw [exp_add]; linarith only [mul_le_mul_of_nonneg_right h hR.le, hR]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by norm_num)

lemma tail_factor (hs : 64 ≤ s) (hR : 0 < R) (hE : R ≤ E) (e : ℕ) :
    s * R * exp (-(R*H s+2*E+11/125*E*e)/R) ≤ 77/1000 * E * (229/250)^e := by
  have he : -(R*H s+2*E+11/125*E*e)/R ≤ -H s + ((-1)+(-1)) + e * (-(11/125)) := by
    rw [div_le_iff₀ hR]; linarith only [hE, mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α:=ℝ) e)]
  have h := mul_le_mul (factor_H hs)
    (pow_le_pow_left₀ (exp_pos _).le
      (show exp (-1) ≤ 368/1000 by linarith only [exp_neg_one_lt_d9]) 2) (by positivity) (by norm_num)
  calc
    _ ≤ s * R * exp (-H s + ((-1)+(-1)) + e * (-(11/125))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
    _ ≤ 77/1000 * E * (229/250)^e := by
      rw [exp_add, exp_nat_mul, ← mul_assoc, exp_add, exp_add, ← sq]
      apply mul_le_mul _ (pow_le_pow_left₀ (exp_pos _).le exp_rate _) (by positivity)
        (by have := hR.trans_le hE; positivity)
      linarith only [mul_le_mul_of_nonneg_right h hR.le, hR, hE]

end OAI.NumberTheory.ABC.Count.Sharp
