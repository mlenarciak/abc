module

public import RatioLimit
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination

/-! A strict finite correction from counting the exceptional columns in
the original energy budget as well as in the error budget. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio.Overlap

open Real Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma expsq (a : ℝ) : (exp a)^2 = exp (2*a) := by
  rw [sq,← exp_add,two_mul]

lemma energy_bound {m e A B x y : ℝ} (X Y : Matrix n n ℂ) (S : Finset n)
    (O : Matrix.unitaryGroup n ℂ) (hO : ∀ j ∉ S, ∀ i, (Y * (O:Matrix n n ℂ)) i j = 0)
    (hX : ∀ i j, ‖X i j‖ ≤ exp m) (hR : ∀ i j, ‖(X-Y) i j‖ ≤ exp e)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : exp (2*x) = A * exp (-2*m))
    (hy : exp (2*y) ≤ A * exp (-2*m) + B * exp (-2*e)) :
    energy (X * (O:Matrix n n ℂ) * diagonal (scale S x y)) ≤
      (Fintype.card n:ℝ) * (Fintype.card n * (A+B)) := by
  let U := (O:Matrix n n ℂ)
  have ht :
      energy (X * U * diagonal (scale S x y)) ≤
      energy (X * U)*(A * exp (-2*m)) + energy ((X-Y)*U)*(B * exp (-2*e)) := by
    unfold energy
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_diagonal,scale]
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (exp_pos _),mul_pow,expsq,hx]
      exact le_add_of_nonneg_right (by positivity)
    · rw [sub_mul,Matrix.sub_apply,hO j hj i,sub_zero,ite_eq_right hj,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow,expsq,← mul_add]
      exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  rw [energy_unitary X O,energy_unitary (X-Y) O] at ht
  refine ht.trans ((add_le_add (mul_le_mul_of_nonneg_right (energy_le X hX) (by positivity))
    (mul_le_mul_of_nonneg_right (energy_le (X-Y) hR) (by positivity))).trans_eq ?_)
  rw [expsq,expsq,neg_mul,neg_mul,exp_neg,exp_neg]
  field_simp

lemma tangent_exp {q A B e t m : ℝ} (hq : 0 < q)
    (hB : 0 ≤ B) (hb : B ≤ q) (h : q-B = A * exp (2*(t-m))) :
    exp (2*(log q/2 - t - B/q*(e-t))) ≤ A*exp (-2*m) + B*exp (-2*e) := by
  have ha := convexOn_exp.2 (Set.mem_univ (-2*t)) (Set.mem_univ (-2*e))
    (div_nonneg (sub_nonneg.mpr hb) hq.le) (div_nonneg hB hq.le)
    (show (q-B)/q + B/q = 1 by rw [← add_div,sub_add_cancel,div_self hq.ne'])
  simp only [smul_eq_mul] at ha
  rw [show 2*(log q/2 - t - B/q*(e-t)) =
    log q + ((q-B)/q*(-2*t)+B/q*(-2*e)) by field_simp; ring,exp_add,exp_log hq]
  refine (mul_le_mul_of_nonneg_left ha hq.le).trans_eq ?_
  rw [mul_add,← mul_assoc q,← mul_assoc q (B/q)]
  rw [mul_div_cancel₀ _ hq.ne',mul_div_cancel₀ _ hq.ne',h,mul_assoc,← exp_add]
  ring_nf

#print axioms tangent_exp
end ABCHeight.Ratio.Overlap
