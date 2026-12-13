module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import QuadBudget
public import SharpScale
import all OAI.NumberTheory.ABC.Rational.ProbesArch
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
The first row block is charged at weight 2u, independently of its nominal degree.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

variable [WeakSide]

open ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational Probes

section
variable {P : Param} {t : Triple} {δ : ℝ} (r : Record P t)

omit [WeakSide] in
private lemma cost_first (hd : 0 ≤ δ) (hu : δ ≤ 1/2) :
    (digitForm r.c).mu δ 0 * step P t ≤
      (t.H + log t.a) / 2 + δ * (t.H - log t.a) + P.eps * t.H := by
  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp' : 0 ≤ 1 / 2 - δ := sub_nonneg.mpr hu
  rw [Form.mu, ite_eq_left rfl]
  linear_combination (1 / 2 + δ) * r.cost_global + (1 / 2 - δ) * ha

omit [WeakSide] in
lemma small_digits (big : P.k ≤ step P t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans big
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]

end

variable {P : Param} {t : Triple} {u : ℝ} (r : Record P t)

private lemma cost (hw : 2*u ≤ 1/2) (ℓ) :
    (digitForm r.c).mu (rateLoss u) ℓ * step P t ≤ 2 * (t.H + P.eps * t.H) := by
  refine (mul_le_mul_of_nonneg_right (mu_le _ (rateLoss_le hw) ℓ) (step_pos P t).le).trans (r.cost_global.trans ?_)
  linarith only [t.H_pos, mul_pos P.epos t.H_pos]

private lemma pay (hu : 0 ≤ u) (hw : 2*u ≤ 1/2) (big : 100 ≤ P.eps * step P t)
    (ℓ) :
    (step P t + 3) * ((digitForm r.c).mu (rateLoss u) ℓ + 2) + step P t ≤
      (digitForm r.c).mu (rateLoss u) ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 3 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (big)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (digitForm r.c).mu (rateLoss u) ℓ ≤ P.eps * t.H := by
    have hm : 0 ≤ (digitForm r.c).mu (rateLoss u) ℓ := (Nat.cast_nonneg _).trans (k_le_mu (digitForm r.c) (rateLoss_pos hu) ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 4 * cost r hw ℓ +
      (digitForm r.c).mu (rateLoss u) ℓ / 4 * ((by norm_num : (12 : ℝ) ≤ 100).trans (big)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃

lemma arch_all (hu : 0 ≤ u) (hw : 2*u ≤ 1/2) (big : 100 ≤ P.eps * step P t)
    {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |(probe (digitForm r.c) u T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (probe_bound (digitForm r.c) hu hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hH := t.H_pos
  have hs := step_pos P t
  linear_combination pay r hu hw big ℓ + cost r hw ℓ +
    5 * t.H * (P.ele.trans (by norm_num : (1:ℝ) / 100 ≤ 1 / 5)) + hs.le

lemma arch_first (hu : 0 ≤ u) (hw : 2*u ≤ 1/2) (big : 100 ≤ P.eps * step P t)
    {T J : ℕ} (hT : 0 < T) (i j) :
    |(probe (digitForm r.c) u T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + (rateLoss u) * (t.H - log t.a) + 4 * P.eps * t.H)) := by
  refine (probe_bound (digitForm r.c) hu hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hs := step_pos P t
  linear_combination pay r hu hw big 0 +
    cost_first r (rateLoss_pos hu) (rateLoss_le hw) + hs.le

end ABCHeight.Quad
