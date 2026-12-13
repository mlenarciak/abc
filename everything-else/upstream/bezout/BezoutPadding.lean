module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0. -/
public import ShiftScale
public import ShiftNominal
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace ABCHeight.Shift
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes ABC.Effective.Rational MvPolynomial

section
variable {P : Param} {t : Triple}

open scoped Transcendence.MvPolynomialNorm in
private lemma entry_bound (c : P.Code) {y : P.Axis → ℤ} {L : ℝ}
    (hL : 1 ≤ L) (hy : ∀ j, ‖y j‖ ≤ exp (L - 1)) (i : Fin 3) :
    ‖eval y ((digitForm c).a i)‖ ≤ exp ((digitForm c).K * L) := by
  have he : 1 ≤ exp (L - 1) := one_le_exp (sub_nonneg.mpr hL)
  have hg (x : Fin P.E) :
      ‖eval y ((digitForm c).g i x)‖ ≤ exp ((digitForm c).n i x * L) := by
    have :=
      mul_le_mul (norm_g c i x) (pow_le_pow_right₀ he ((digitForm c).deg i x))
        (by positivity) (by positivity)
    refine (norm_eval_le_pow he hy _).trans (this.trans ?_)
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  have hk : (digitForm c).k i ≤ ((digitForm c).K : ℝ) :=
    Nat.cast_le.mpr ((digitForm c).k_le i)
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hL)))
  simp only [Form.a, map_prod, map_pow, Form.k, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul,
    mul_assoc, exp_sum]
  refine (Finset.norm_prod_le ..).trans (Finset.prod_le_prod₀ (by intros; positivity) ?_)
  intro x _
  rw [exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (by positivity) (hg x) _)

lemma digit_lower (r : Record P t) (big : 2 ≤ step P t) :
    (P.k : ℝ) ≤ 2 * (digitForm r.c).K := by
  have h : ‖eval r.z ((digitForm r.c).a 2)‖ ≤ exp ((digitForm r.c).K * (step P t + 2)) := by
    refine entry_bound r.c (by linarith) ?_ _
    intro j
    rw [Int.norm_eq_abs]
    refine (r.z_bound j).trans ?_
    have he := one_le_exp (step_pos P t).le
    rw [show step P t + 2 - 1 = step P t + 1 by ring, exp_add]
    linarith only [he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (exp_pos (step P t)).le]
  rw [r.eval_entry, Int.norm_natCast] at h
  have hh : t.H ≤ (digitForm r.c).K * (step P t + 2) :=
    (log_le_iff_le_exp (show 0 < (t.c:ℝ) from Nat.cast_pos.mpr t.cpos)).mpr h
  apply le_of_mul_le_mul_right _ (step_pos P t)
  rw [k_step]
  linear_combination hh + ((digitForm r.c).K:ℝ) * big

end


namespace Setup
variable (C : Setup)

lemma cover_unit (r : Record C.param C.t) (ρ w : ℝ)
    (hρ : 4*ρ = C.τ) (hw : (w-C.d)*C.U = (C.T:ℝ)-C.U+C.τ*C.U) :
    let K := ((digitForm r.c).K:ℝ)
    K*(C.T-(C.U:ℝ)) + (C.T:ℝ) + (K+C.k)*ρ*C.T ≤ K*(w-C.d)*C.U := by
  intro K
  have hk : (C.k:ℝ) ≤ 2*K := digit_lower r
    ((by linarith only [ten_le_k C.param] : (2:ℝ) ≤ C.param.k).trans C.encode_step)
  have hk' : 100 ≤ C.τ * C.k := hundred_le_eps_mul_k C.param
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hp := C.τpos
  have h0 : 50 ≤ C.τ * K := by linear_combination hk'/2 + C.τ/2*hk
  have ht := C.T_pos
  linear_combination -K*hw + K*C.τ*C.floor_ratio + C.T/50*h0 +
    C.τ*C.T/4 * hk + (K+C.k)*C.T/4 * hρ + 3/100 * (mul_nonneg (mul_nonneg hp.le hK) ht.le)

end Setup
end ABCHeight.Shift
