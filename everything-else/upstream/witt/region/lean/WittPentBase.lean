import WittPentSeedEval

/-! # The uncorrected endpoint and middle pairs -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector MvPolynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

omit [Infinite k] [CharP k p] in
lemma leftW_axis (t : k) : eval (axis t) (leftW p) = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [leftW,map_sub,map_sub,← WittVector.map_coeff,eval_carry]
  simp [axis,z0,lowV,carry,drop_coeff,zero_pow hp.ne']

omit [Infinite k] [CharP k p] in
lemma leftB_axis (t : k) : eval (axis t) (leftB p) = t := by
  have hp := (Fact.out : p.Prime).pos
  change eval (WittVector.mk p (axis t)).coeff _ = _
  rw [eval_leftB]
  simp [axis,drop_coeff,zero_pow hp.ne',zero_pow (pow_pos hp 2).ne']

lemma first_base : Pair k p 1 (p^2) (4*p^2) := by
  apply Twin.pair (inv_eval (by decide : 3 < 4)) (cost_three _) cost_inv_three
  intro t
  rw [eval_X]
  exact ite_eq_left rfl

lemma center_base : Pair k p 1 (2*p^2) (3*p^2) :=
  Twin.pair twin_B cost_leftB cost_targetB leftB_axis

end ABCHeight.WittArc.Pent
