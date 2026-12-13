module

/- Explicit real constants for the exponential stop-loss estimate. -/

public import GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Shift

open OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Tilt Finset Real

variable {s : ℕ} {R E : ℝ}

lemma harmonic_margin (hs : 128 ≤ s) : log s + 573/1000 ≤ H s := by
  have ha : 573/1000 ≤ eulerMascheroniSeq 127 := by
    unfold eulerMascheroniSeq
    rw [show (127:ℕ)+1 = (2:ℝ)^7 by norm_num, log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have h := ha.trans (strictMono_eulerMascheroniSeq.monotone (show 127 ≤ s-1 by omega))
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

lemma factor_H (hs : 128 ≤ s) : (s:ℝ) * exp (-H s) ≤ 565/1000 := by
  have hx : exp (-(573/1000)) ≤ 565/1000 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h := exp_floor (573/4000) (by norm_num) 4
    rw [show (↑(4:ℕ):ℝ)*(573/4000) = 573/1000 by norm_num] at h
    linarith only [h]
  have he : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  rw [← exp_log he, ← exp_add]
  exact (exp_le_exp.mpr (show log s + -H s ≤ -(573/1000) by
    linarith only [harmonic_margin hs])).trans hx

lemma exp_rate : exp (-(33/200)) ≤ 106/125 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h := exp_floor (33/800) (by norm_num) 4
  rw [show (↑(4:ℕ):ℝ)*(33/800) = 33/200 by norm_num] at h
  linarith only [h]

lemma geometric_tail (J : ℕ) :
    ∑ e ∈ Icc 2 J, (106/125:ℝ)^e / e ≤ 1037/1000 := by
  have hlog : -log (1 - 106/125) ≤ 377/200 := by
    rw [← log_inv, log_le_iff_le_exp (by norm_num)]
    have h := exp_floor (377/6400) (by norm_num) 32
    rw [show (↑(32:ℕ):ℝ)*(377/6400) = 377/200 by norm_num] at h
    linarith only [h]
  let f (n : ℕ) := (106/125:ℝ)^(n+1)/(n+1)
  have ht := sum_le_hasSum ({0} ∪ Icc 1 (J-1)) (fun n _ => show 0 ≤ f n by unfold f; positivity)
    (hasSum_pow_div_log_of_abs_lt_one (x:=106/125) (by norm_num))
  rw [sum_union (by simp), sum_singleton] at ht
  have he : ∑ e ∈ Icc 2 J, (106/125:ℝ)^e / e = ∑ n ∈ Icc 1 (J-1), f n := by
    refine sum_bij' (fun e _ => e-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_
    · intro e he; rw [mem_Icc] at *; omega
    · intro n hn; rw [mem_Icc] at *; omega
    · intro e he; rw [mem_Icc] at he; omega
    · intros; omega
    · intro e he
      unfold f
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (by have := (mem_Icc.mp he).1; omega)]
  have h0 : f 0 = 106/125 := by norm_num [f]
  rw [he]
  linarith only [ht, h0, hlog]

lemma one_factor (hs : 128 ≤ s) (hR : 0 < R) (hE : R ≤ E) :
    s * R * exp (-(R*H s+1333/1000*E)/R) ≤ 1495/10000 * E := by
  have he : -(R*H s+1333/1000*E)/R ≤ -H s + -(1333/1000) := by
    rw [div_le_iff₀ hR]; linarith only [hE]
  have hx : 565/1000 * exp (-(1333/1000)) ≤ 1495/10000 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have h := exp_floor (1333/16000) (by norm_num) 16
    rw [show (↑(16:ℕ):ℝ)*(1333/16000) = 1333/1000 by norm_num] at h
    linarith only [h]
  have h := (mul_le_mul_of_nonneg_right (factor_H hs) (exp_pos _).le).trans hx
  calc
    _ ≤ s * R * exp (-H s + -(1333/1000)) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
    _ ≤ 1495/10000 * R := by rw [exp_add]; linarith only [mul_le_mul_of_nonneg_right h hR.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by norm_num)

lemma tail_factor (hs : 128 ≤ s) (hR : 0 < R) (hE : R ≤ E) (e : ℕ) :
    s * R * exp (-(R*H s+7/6*E+33/200*E*e)/R) ≤ 1763/10000 * E * (106/125)^e := by
  have he : -(R*H s+7/6*E+33/200*E*e)/R ≤ -H s + -(7/6) + e * (-(33/200)) := by
    rw [div_le_iff₀ hR]; linarith only [hE, mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α:=ℝ) e)]
  have hx : 565/1000 * exp (-(7/6)) ≤ 1763/10000 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have h := exp_floor (7/96) (by norm_num) 16
    rw [show (↑(16:ℕ):ℝ)*(7/96) = 7/6 by norm_num] at h
    linarith only [h]
  have h := (mul_le_mul_of_nonneg_right (factor_H hs) (exp_pos _).le).trans hx
  calc
    _ ≤ s * R * exp (-H s + -(7/6) + e * (-(33/200))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)
    _ ≤ 1763/10000 * E * (106/125)^e := by
      rw [exp_add, exp_nat_mul, ← mul_assoc, exp_add]
      apply mul_le_mul _ (pow_le_pow_left₀ (exp_pos _).le exp_rate _) (by positivity)
        (by have := hR.trans_le hE; positivity)
      linarith only [mul_le_mul_of_nonneg_right h hR.le, hE]

end OAI.NumberTheory.ABC.Count.Shift
