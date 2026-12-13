module

public import ABCAsymmetric
import Mathlib.Tactic.LinearCombination

/-! No small-radical cost remains in the conclusion if the summand
has log radical at most a specified fraction of the allowed error. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational

theorem large_height {m : ℕ} (hm : 100000 ≤ m) {H : ℝ} (h : Digits.cost (m^2) ≤ H) :
    640000*(m:ℝ) ≤ H := by
  refine le_trans ?_ ((Digits.cost_lower (size hm)).trans h)
  have h1 : (1:ℝ) ≤ m := Nat.one_le_cast.mpr (by omega)
  rw [Nat.cast_pow, ← pow_mul]
  have h2 := le_self_pow₀ h1 (by decide : (2*48:ℕ) ≠ 0)
  have hx (x : ℝ) : x ≤ exp x := by linarith only [add_one_le_exp x]
  exact (mul_le_mul (by norm_num : (640000:ℝ) ≤ 10^32) h2 (by positivity)
    (by norm_num)).trans ((hx _).trans (hx _))

theorem smooth_at {m b c : ℕ} (hm : 100000 ≤ m) (hb : 0 < b) (he : 1+b=c)
    (hr : 6400*(m:ℝ)*log (radical b) ≤ log c) (hH : Digits.cost (m^2) ≤ log c) :
    (m:ℝ)*(log c - log (radical c)) < (22401/100)*log c := by
  let t : Triple := ⟨1,b,c,by decide,hb,he,Nat.coprime_one_left b⟩
  have h := exact_at certificate t hm hH
  change log c < log (radical c) + 32*log (radical (1*b)) +
      (224*(1/(m:ℝ)) + 336*(1/((m^2:ℕ):ℝ)))*log c +
      (64*(1/(m:ℝ)) + 64*(1/((m^2:ℕ):ℝ)))*log (1:ℕ) at h
  simp only [one_mul, Nat.cast_one, log_one, mul_zero, add_zero, Nat.cast_pow] at h
  have hp : (100000:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith only [hp]
  have hH' : 0 < log c := t.H_pos
  have h1 := mul_lt_mul_of_pos_left h hpos
  have hz : (m:ℝ)*(1/(m:ℝ)) = 1 := by field_simp
  have hz' : (m:ℝ)*(1/(m:ℝ)^2) = 1/(m:ℝ) := by field_simp
  have hb' : (336:ℝ)*(1/m) ≤ 1/200 := by
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    linarith only [hp]
  linear_combination h1 + hr/200 + log c*hb' + 224*log c*hz + 336*log c*hz'

theorem smooth_fixed {m b c : ℕ} (hm : 100000 ≤ m) (hb : 0 < b) (he : 1+b=c)
    (hr : log (radical b) ≤ 100) (hH : Digits.cost (m^2) ≤ log c) :
    (m:ℝ)*(log c - log (radical c)) < (22401/100)*log c := by
  apply smooth_at hm hb he _ hH
  refine le_trans ?_ (large_height hm hH)
  linear_combination 6400*(m:ℝ)*hr

end ABCHeight.Asym
