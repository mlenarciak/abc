module

public import BezoutPatch
import DigitTransport.Bounds
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement

@[expose] public section
noncomputable section

namespace ABCHeight.Shift.Setup
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes ABC.Effective.Rational MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-!
Extra digit polynomials fit in the spare height in the small replacements.
-/

namespace Spare
variable {P : Param}

lemma aux_bound {y : P.Axis → ℤ} {L : ℝ} (hL : 1 ≤ L)
    (hy : ∀ j, ‖y j‖ ≤ exp (L-1)) (i : Fin 3) :
    ‖eval y (aux P i)‖ ≤ exp ((P.k:ℝ)^2*L) := by
  have he : 1 ≤ exp (L - 1) := one_le_exp (sub_nonneg.mpr hL)
  have hn : ‖aux P i‖ ≤ exp ((P.k + 1:ℕ):ℝ) :=
    (Digits.norm_le _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have hd : (aux P i).totalDegree ≤ P.k + 1 := Digits.degree _ _
  refine (norm_eval_le_pow he hy _).trans ((mul_le_mul hn (pow_le_pow_right₀ he hd)
    (by positivity) (by positivity)).trans ?_)
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have h : ((P.k+1:ℕ):ℝ) ≤ (P.k:ℝ)^2 := by
    push_cast
    nlinarith only [ten_le_k P,sq_nonneg ((P.k:ℝ)-5)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le_one.trans hL))
  exact le_of_eq (by ring)

lemma scale_bound {y : P.Axis → ℤ} {L : ℝ} (hL : 1 ≤ L)
    (hy : ∀ j, ‖y j‖ ≤ exp (L-1)) (c : P.Code) :
    ‖eval y (scalePoly c)‖ ≤ exp (2 * (P.k:ℝ)^2*L + 1) := by
  let R := exp ((P.k:ℝ)^2*L)
  have he (i : Fin 3) : ‖eval y (aux P i) * eval y ((digitForm c).a i)‖ ≤ R * R :=
    (norm_mul_le ..).trans
      (mul_le_mul (aux_bound hL hy i) (entry_bound c hL hy i) (norm_nonneg _) (exp_pos _).le)
  rw [scalePoly,map_sub,map_mul,map_mul]
  refine (norm_sub_le ..).trans ((add_le_add (he _) (he _)).trans ?_)
  rw [← two_mul,add_comm,exp_add,mul_assoc]
  have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have hid : exp (2*((P.k:ℝ)^2*L)) = R*R := by
    rw [two_mul,exp_add]
  rw [hid]
  exact mul_le_mul_of_nonneg_right h₂ (by unfold R; positivity)

lemma fit (C : Setup) :
    2 * (C.k:ℝ)^2 * ((C.k:ℝ)^3 * C.X^4 + 1) + 1 ≤ C.X^5 := by
  have ha := mul_le_mul_of_nonneg_right (C.power (by decide : 6 ≤ 10000)) (pow_nonneg C.X_pos.le 4)
  have hk := ten_le_k C.param
  change (10:ℝ) ≤ C.k at hk
  have ht := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (pow_nonneg C.k_pos.le 5) (pow_nonneg C.X_pos.le 4))
  have hr := mul_le_mul_of_nonneg (pow_le_pow_right₀ C.one_le_k (by decide : 2 ≤ 5))
    (one_le_pow₀ (n := 4) C.one_le_X) (pow_nonneg C.k_pos.le _) (pow_nonneg C.X_pos.le _)
  linarith only [ha,ht,hr,one_le_pow₀ (n := 2) C.one_le_k]

lemma patch_bound (C : Setup) (c : C.param.Code) (y : C.param.Axis → ℤ)
    (hy : ∀ j, |(y j : ℝ)| ≤ exp ((C.k:ℝ)^3 * C.X^4)) (j : C.param.Axis) :
    |(patch y (eval y (scalePoly c)) j : ℝ)| ≤ exp (C.X^5) := by
  by_cases hj : j = scalePos C.param
  · subst j
    rw [patch,Function.update_self,← Int.norm_eq_abs]
    refine le_trans ?_ (exp_le_exp.mpr (fit C))
    have hL : 1 ≤ (C.k:ℝ)^3*C.X^4 + 1 := by
      have := C.X_pos
      linarith only [mul_nonneg (pow_nonneg C.k_pos.le 3) (pow_nonneg C.X_pos.le 4)]
    exact scale_bound hL (fun i => by rw [Int.norm_eq_abs,add_sub_cancel_right]; exact hy i) c
  rw [patch,Function.update_of_ne hj]
  refine (hy j).trans (exp_le_exp.mpr ?_)
  rw [pow_succ' C.X 4]
  exact mul_le_mul_of_nonneg_right (C.power (by decide)) (pow_nonneg C.X_pos.le _)

end Spare

end ABCHeight.Shift.Setup
