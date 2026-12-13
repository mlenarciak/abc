module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Cost.MarkedSpec
import OAI.NumberTheory.ABC.Cost.Geometry
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.ABC.Cost.MarkedTools
import DigitTransport.ScaleLogs
import DigitTransport.ScalePower

/-!
# The contradiction in numbers

Set Δ=nWPS^7.  All comparisons of costs will be relative to the
following reference level:
stack benchmark P + packet-wire cost + wire cost AT * log m
(m distinguished-position choices).

* Ideal: loss ≤ 3Δ on stack, gain ≥ 4Δ from the AMT bonus over
  wire cost.
* Actual test: no loss on stack, additional wire cost ≤ Δ (ambient
  space instead of packet).
* Errors: saving n S^14 overwhelms even paying for m at full width
  instead of AT.
* Marked tensor fee, binary sums and recovery toll: small.
-/

namespace OAI.NumberTheory.ABC.DigitTransport.Cost.Final
open OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor Real

variable (σ : Scale)

local notation "AT" => dist σ.scene.A σ.scene.T
local notation "w" => Flat.width σ.scene.sites
local notation "Δ" => ((σ.n : ℝ) * (σ.S ^ 7 * σ.W * packetScale σ.S))

private lemma enlarged : 30000*σ.S^7 ≤ Δ := by
  have hc : 30000 ≤ packetScale σ.S := by
    have hg : (1:ℝ) ≤ log σ.S := by
      have hh := log_le_log (by norm_num) σ.hS
      rw [log_pow, Nat.cast_ofNat] at hh
      have le := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤10)
      linarith only [hh,le,Real.log_two_gt_d9]
    linarith only [packetScale_budget σ.S,hg]
  have hw := σ.W_pos
  have hs := σ.S_pos
  have hp := packetScale_pos σ.S
  rw [mul_comm 30000]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ σ.n by exact_mod_cast σ.hn))
  exact mul_le_mul (le_mul_of_one_le_right (by positivity) σ.one_le_W) hc (by norm_num) (by positivity)

private lemma tiny : σ.S^7 ≤ Δ / 100 := by
  linarith only [enlarged σ,pow_nonneg σ.S_pos.le 7]

private lemma one : 1 ≤ Δ / 100 := (one_le_pow₀ σ.one_le_S).trans (tiny σ)

private lemma span : AT + 2 ≤ σ.S ^ 6 := by
  rw [Scene.dist_AT]
  rw [show σ.scene.g = 13000000 * σ.S^4 * σ.W from rfl]
  linarith only [one_le_pow₀ (n := 5) σ.one_le_S,
    mul_le_mul_of_nonneg_left σ.W_hi (pow_nonneg σ.S_pos.le 4),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg σ.S_pos.le 5)]

public lemma width : w + 1 ≤ σ.S ^ 6 := by
  have : σ.scene.t ^ 2 ≤ 1 := by
    nlinarith only [σ.scene.th.1, σ.scene.th.2]
  linear_combination σ.scene.width_upper + this + span σ

private lemma fee : markingCost σ ≤ 2 * (Δ / 100) := by
  have := σ.one_le_S
  rw [markingCost, Scale.zeta, one_div, div_inv_eq_mul, two_mul]
  refine add_le_add (one σ) ?_
  calc
    _ ≤ σ.S ^ 6 * 300 * σ.S := by gcongr; exact width σ
    _ = 300 * σ.S ^ 7 := by ring
    _ ≤ _ := by
      linarith only [enlarged σ]

private lemma bit : w * log 2 ≤ Δ / 100 := by
  have := σ.one_le_S
  calc
    _ ≤ σ.S ^ 6 * 1 := mul_le_mul
      (by linarith only [width σ])
      (by linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)])
      (log_nonneg (by norm_num)) (by positivity)
    _ ≤ σ.S ^ 7 := by rw [mul_one]; gcongr; decide
    _ ≤ _ := tiny σ

/-- Wire premium. -/
private lemma premium : AT * (σ.n * (σ.S ^ 3 * packetScale σ.S / 25000000)) ≤ 3/5 * Δ := by
  have := σ.one_le_S
  have := packetScale_pos σ.S
  calc
    _ ≤ 15000000 * σ.S^4 * σ.W * (σ.n * (σ.S ^ 3 * packetScale σ.S / 25000000)) := by
      have h : AT ≤ 15000000 * σ.S^4 * σ.W := by
        rw [Scene.dist_AT, show σ.scene.g = 13000000 * σ.S^4 * σ.W from rfl]
        linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 4) σ.one_le_S) σ.one_le_W]
      gcongr
    _ = 3/5 * (σ.n * (σ.S ^ 7 * σ.W * packetScale σ.S)) := by ring

private lemma rate : σ.scene.t ^ 2 * σ.B = (σ.S ^ 7 * σ.W * packetScale σ.S) := by
  have := σ.S_pos
  have := σ.W_pos
  change (1 / (96000000 * σ.S ^ 5 * σ.W * Real.sqrt σ.S)) ^ 2 * (9216000000000000 * σ.S ^ 18 * σ.W^3 * packetScale σ.S) = _
  rw [div_pow,mul_pow,Real.sq_sqrt σ.S_pos.le]
  field_simp; ring

/-- Ideal gain at m = mstar. -/
private lemma gain :
    AT * log σ.mstar + 4 * Δ ≤ Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  linear_combination
    log σ.mstar * σ.scene.width_lower +
    (σ.scene.t ^ 2 / 10) * σ.le_log_mstar -
    4 * (σ.n : ℝ) * rate σ

/-- Cost of paying full width at m = mstar. -/
private lemma full : w * log σ.mstar ≤ AT * log σ.mstar + σ.n * σ.S ^ 14 := by
  have : 0 ≤ log σ.mstar := log_natCast_nonneg _
  have small : 41 * (σ.S ^ 7 * σ.W * packetScale σ.S) ≤ σ.S ^ 14 := by
    refine le_trans ?_ (σ.mul_power_le (a := 9) (by norm_num : (41:ℝ) ≤ 10^10) (by decide))
    rw [show σ.S^9=σ.S^7*σ.S*σ.S by ring]
    have := σ.W_pos
    have := σ.S_pos
    have := packetScale_pos σ.S
    gcongr
    · exact σ.W_hi
    · exact packetScale_le σ.hS
  linear_combination
    log σ.mstar * σ.scene.width_upper +
    σ.scene.t ^ 2 * σ.log_mstar_le +
    41 * (σ.n : ℝ) * rate σ + (σ.n : ℝ) * small

/-- Activation gives the opposite (weak) inequality. Here b and v
stand for log packet and log ambient dimensions respectively. -/
public theorem mismatch {u P v b : ℝ} (hu : u ≤ P) (hv : v ≤ σ.n * (σ.S ^ 3 * packetScale σ.S / 25000000) + b) :
    markingCost σ +
        max
          (u + AT * log σ.mstar + AT * v)
          (P + AT * b - σ.n * σ.S ^ 14 + w * (log σ.mstar + log 2)) +
        2 * w * log 2 + 1 <
      P - 3 * σ.n * (σ.S ^ 7 * σ.W * packetScale σ.S) +
        Flat.width {σ.scene.A, σ.scene.M, σ.scene.T} * log σ.mstar + AT * b := by
  have gap : 0 < Δ := by linarith only [one σ]
  have upper :
      max
        (u + AT * log σ.mstar + AT * v)
        (P + AT * b - σ.n * σ.S ^ 14 + w * (log σ.mstar + log 2)) ≤
      P + AT * b + AT * log σ.mstar + 3/5 * Δ :=
    max_le
      (by linear_combination hu + AT * hv + premium σ)
      (by linear_combination full σ + bit σ + (59/100) * gap.le)
  linear_combination fee σ + upper + 2 * bit σ + one σ + (7/20) * gap + gain σ

end OAI.NumberTheory.ABC.DigitTransport.Cost.Final

namespace OAI.NumberTheory.ABC.DigitTransport.Cost
open OAI.NumberTheory.ABC.Cost

open Finset
open Real (exp)

-- Adapted from ABC/Cost/MarkedTools.lean, markedTensor_pigeonhole.
private lemma short_pigeonhole {x : ℝ} {N : ℕ}
    (hx : 1 ≤ x) (hN : exp (42*x) ≤ N)
    (f : ℕ → ℝ) (hf : f N - f 1 ≤ x) :
    ∃ i : Fin N, 1 ≤ i.val ∧
      ∀ k : ℝ, 0 ≤ k → k ≤ 2 * exp (40*x) →
      k * f (i.val+1) ≤ k * f i.val + 1 := by
  have hnx : (1 : ℝ) < N := lt_of_lt_of_le
    ((lt_add_of_pos_left _ (by linarith : 0 < 42*x)).trans_le (Real.add_one_le_exp _))
    hN
  have hn : 1 < N := by exact_mod_cast hnx
  have hxp : 1 ≤ exp (40*x) := Real.one_le_exp (by linarith)
  have h : (∑ i ∈ Ico 1 N, 2 * exp (40*x) * (f (i+1) - f i)) ≤
      ∑ _i ∈ Ico 1 N, (1 : ℝ) := by
    rw [← mul_sum, sum_Ico_sub _ hn.le, sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one, Nat.cast_sub hn.le, Nat.cast_one]
    calc
      _ ≤ 2 * exp (40*x) * x := by gcongr
      _ = (2*x + 1) * exp (40*x) - exp (40*x) := by ring
      _ ≤ exp (2*x) * exp (40*x) - 1 := by
        gcongr
        exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [← Real.exp_add, show 2*x + 40*x = 42*x by ring]
        gcongr
  obtain ⟨i,hi,hstep⟩ := exists_le_of_sum_le (nonempty_Ico.mpr hn) h
  obtain ⟨hip,hin⟩ := mem_Ico.mp hi
  refine ⟨⟨i,hin⟩,hip,fun k hk hku => ?_⟩
  rw [← sub_le_iff_le_add', ← mul_sub]
  rcases le_total 0 (f (i+1) - f i) with hpos|hneg
  · exact (mul_le_mul_of_nonneg_right hku hpos).trans hstep
  · exact (mul_nonpos_of_nonneg_of_nonpos hk hneg).trans zero_le_one

/-- A price range of at most `3 * σ.n * (σ.S ^ 7 * σ.W * packetScale σ.S)` forces a small increment.
Apply the classical pigeonhole estimate to twice the price. -/
public lemma small_step {σ : Scale} (f : ℕ → ℝ)
    (bd : f σ.N - f 1 ≤ 3 * σ.n * (σ.S ^ 7 * σ.W * packetScale σ.S)) :
    ∃ i : Fin σ.N, 1 ≤ i.val ∧ f (i.val + 1) ≤ f i.val + 1 / (2 * σ.mstar) := by
  have hs := σ.one_le_S
  have hm : (0 : ℝ) < σ.mstar := Nat.cast_pos.mpr σ.mstar_pos
  obtain ⟨i, hi, step⟩ := short_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _) (fun j => 2 * f j) (by
      calc
        _ ≤ 6 * σ.n * (σ.S ^ 7 * σ.W * packetScale σ.S) := by linear_combination 2 * bd
        _ ≤ σ.n * σ.B := by
          unfold Scale.B
          rw [mul_comm 6, mul_assoc]
          have := packetScale_pos σ.S
          have hw := σ.one_le_W
          rw [← mul_assoc 6 (σ.S^7*σ.W),← mul_assoc 6 (σ.S^7)]
          have hg : σ.W ≤ σ.W^3 := le_self_pow₀ hw (by decide)
          gcongr <;> norm_num)
  specialize step σ.mstar hm.le (by rw [← mul_assoc]; exact σ.mstar_le)
  refine ⟨i, hi, ?_⟩
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linear_combination step

end OAI.NumberTheory.ABC.DigitTransport.Cost
