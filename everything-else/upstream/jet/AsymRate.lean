module

public import AsymBuild
public import ChannelCost
import DigitTransport.OneTarget
import Mathlib.Tactic.LinearCombination

/-!
The asymmetric radical bound with the certificate assumption isolated.
All numeric conditions are imposed before instantiating the rational data.
-/

@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open ABCHeight.Sharp
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes

variable {m : ℕ}

lemma size (hm : 100000 ≤ m) : 10^10 ≤ ((m^2:ℕ):ℝ) := by
  rw [Nat.cast_pow]
  exact (by norm_num : (10:ℝ)^10 ≤ 100000^2).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm) 2)

lemma epsilon_small (hm : 100000 ≤ m) : 2*(1/(m:ℝ)) ≤ 1/2 := by
  have hp : (100000:ℝ) ≤ m := by exact_mod_cast hm
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hp] : (0:ℝ) < m)]
  linarith only [hp]

lemma overhead (hm : 100000 ≤ m) : 1/((m^2:ℕ):ℝ) ≤ 1/(m:ℝ)/1000 := by
  have hp : (100000:ℝ) ≤ m := by exact_mod_cast hm
  rw [Nat.cast_pow, div_div]
  have h : (0:ℝ) < m := by linarith
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by linarith only [hp]) h.le

theorem exact_at (cert : CertInput) (t : Triple) (hm : 100000 ≤ m)
    (hH : Digits.cost (m^2) ≤ t.H) :
    t.H < log (radical t.c) + 32*log (radical (t.a*t.b)) +
      (224*(1/(m:ℝ)) + 336*(1/((m^2:ℕ):ℝ)))*t.H +
      (64*(1/(m:ℝ)) + 64*(1/((m^2:ℕ):ℝ)))*log t.a := by
  obtain ⟨P,hp,hs,hW⟩ := Digits.realize_standard (size hm) hH
  have hm' : 0 < m := by omega
  have he : 0 < 1/(m:ℝ) := by positivity
  have hw := epsilon_small hm
  let C : Setup := ⟨P,t,1/(m:ℝ),he,by linarith only [hw,he],hp⟩
  have hτ : C.τ ≤ C.ε := by
    change 1/P.W ≤ 1/(m:ℝ)
    rw [hW]
    linarith only [overhead hm, he]
  by_contra! h
  have bad : deficit C := by
    unfold deficit Setup.τ
    change _ + (224*(1/(m:ℝ)) + 336*(1/P.W))*t.H +
      (64*(1/(m:ℝ)) + 64*(1/P.W))*log t.a ≤ t.H
    rwa [hW]
  obtain ⟨e⟩ := build cert C (by omega : 1000 ≤ m) hs rfl hw hτ bad
  exact one_target _ _ e

theorem bound_at (cert : CertInput) (t : Triple) (hm : 100000 ≤ m)
    (hH : Digits.cost (m^2) ≤ t.H) :
    t.H < log (radical t.c) + 32*log (radical (t.a*t.b)) +
      (225*t.H + 65*log t.a)/(m:ℝ) := by
  refine (exact_at cert t hm hH).trans_le ?_
  have h := overhead hm
  have hh := t.H_pos
  have ha := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr t.apos)
  have hp : (0:ℝ) ≤ 1/m := by positivity
  simp only [div_eq_mul_inv] at h hp ⊢
  linear_combination (336*t.H + 64*log t.a)*h +
    (664/1000*t.H+936/1000*log t.a)*hp

theorem at_height (cert : CertInput) (t : Triple) (hm : 100000 ≤ m)
    (hH : exp (exp (145*10^30*(m:ℝ)^108)) ≤ t.H) :
    t.H < log (radical t.c) + 32*log (radical (t.a*t.b)) +
      (225*t.H + 65*log t.a)/(m:ℝ) := by
  apply bound_at cert t hm
  refine (Digits.cost_upper (size hm)).trans ?_
  rw [Nat.cast_pow, ← pow_mul]
  exact hH

theorem one_at_height (cert : CertInput) {b : ℕ} (hb : 1 ≤ b) (hm : 100000 ≤ m)
    (hH : exp (exp (145*10^30*(m:ℝ)^108)) ≤ log (1+b:ℕ)) :
    log (1+b:ℕ) < log (radical (1+b)) + 32*log (radical b) +
      (225*log (1+b:ℕ))/(m:ℝ) := by
  let t : Triple := ⟨1,b,1+b,by decide,hb,rfl,Nat.coprime_one_left b⟩
  have h := at_height cert t hm hH
  change log (1+b:ℕ) < log (radical (1+b)) + 32*log (radical (1*b)) +
      (225*log (1+b:ℕ) + 65*log (1:ℕ))/(m:ℝ) at h
  simpa only [one_mul, Nat.cast_one, log_one, mul_zero, add_zero] using h

end ABCHeight.Asym
