module

public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import all OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof
import Mathlib.Tactic
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
Cost of one deferred matching step. Adapted from OpenAI,
openai/math 0a7d702, Transport/ExpansionSchedule{,Proof} (Apache-2.0).
We separate the log scale X of the current box from the terminal Y.
-/

namespace OAI.NumberTheory.ABC.Transport.Delayed

open Expansion Real

public structure Fund (s a X Y σ h ℓ : ℝ) : Prop where
  scale : s^6 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * (exp (-X/16) + 10 * s^3 * σ / a + exp (-X/16)) + exp (-Y/(32*s)) ≤ ℓ

/-- The final matching cost fits inside the taper of the original
schedule once the ending scale is at least 4s times the starting one. -/
public theorem end_taper {s L X Y : ℝ}
    (hs : 10^6 ≤ s) (hL : s^6 ≤ L) (hx : L ≤ X) (hy : X ≤ Y) (hz : 4*s*L ≤ Y) :
    exp (-Y/(32*s)) ≤ exp (-L/16) * sqrt (X/Y) := by
  have sp : 0 < s := by linarith
  have sx : 1 ≤ X := (one_le_pow₀ (by linarith : 1 ≤ s)).trans (hL.trans hx)
  have sy := sx.trans hy
  have yp : 0 < Y := zero_lt_one.trans_le sy
  have h₀ : Y ≤ exp (Y/(64*s)) := by
    refine le_trans ?_ (quadratic_le_exp_of_nonneg (by positivity))
    have h₁ : 8192*s^2 ≤ Y := by scl only [hs,hL,hx,hy]
    have h₂ : Y ≤ (Y/(64*s))^2/2 := by
      field_simp
      linarith only [h₁]
    linarith only [h₂,show 0 ≤ Y/(64*s) by positivity]
  have h₃ : exp (-Y/(64*s)) ≤ sqrt (X/Y) := by
    rw [neg_div,exp_neg]
    refine le_trans (one_div_le_one_div_of_le yp h₀ |>.trans' (one_div _).symm.le) ?_
    apply le_sqrt_of_sq_le
    field_simp
    exact one_le_mul_of_one_le_of_one_le sy sx
  rw [show -Y/(32*s) = -Y/(64*s) + -Y/(64*s) by ring,exp_add]
  refine mul_le_mul (exp_le_exp.mpr ?_) h₃ (exp_pos _).le (exp_pos _).le
  field_simp
  linarith only [hz]

variable {s R L : ℝ} (H : Large s R L)

include H

private lemma offset {X σ : ℝ} (hX : L ≤ X) (hσ : exp (-X/16) ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd := exp_pos (-X/16)
  calc
    _ ≤ 1000*s^2 / exp (-X/16)^2 := by gcongr; norm_num
    _ ≤ overhead s L / exp (-X/16)^2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead,← Real.exp_nat_mul,← Real.exp_sub,Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith only [H.s_one, H.L_pos, hX]

private lemma leakage {a X Y σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : exp (-X/16) ≤ σ) (hY : exp (-Y/(32*s)) ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * (exp (-X/16) + 10*s^3*σ/a + exp (-X/16)) + exp (-Y/(32*s)) ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < exp (-X/16) := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < (exp (-X/16) + 10*s^3*σ/a + exp (-X/16)) := by positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * (exp (-X/16) + 10*s^3*σ/a + exp (-X/16)) + overhead s L * exp (-Y/(32*s)) :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left (exp_pos _).le H.overhead_one)
    _ = overhead s L * (exp (-X/16) + exp (-X/16) + exp (-Y/(32*s)) + 10 * s^3 * σ * (1 / a)) := by
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by
        rw [show 3*σ = σ+σ+σ by ring]
        gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]

private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : exp (-X/16) ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (offset H hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < exp (-X/16) from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp; ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr


end OAI.NumberTheory.ABC.Transport.Delayed
