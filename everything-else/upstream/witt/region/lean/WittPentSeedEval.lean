import WittPentSeedCost

/-! # Evaluation of the two polynomial forms of the central section -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector MvPolynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime]

lemma eval_carry (v : ℕ → k) (U V D : MP k) :
    WittVector.map (eval v) (carry p D U V) =
      carry p (eval v D) (eval v U) (eval v V) := by
  rw [carry,drop_map,map_sub,map_add,map_teichmuller,map_teichmuller,
    map_teichmuller,map_pow,carry]

lemma point_low (Z : WittVector p k) :
    truncate 2 (drop (drop (WittVector.map (eval Z.coeff) (point p k)))) =
      truncate 2 (drop (drop Z)) := by
  change truncate 2 (drop (drop (readAt (point p k) Z.coeff))) = _
  rw [point_eval]
  apply TruncatedWittVector.ext
  intro i
  change cut4 Z.coeff (i+1+1) = Z.coeff (i+1+1)
  exact ite_eq_left (by omega)

lemma eval_leftB (Z : WittVector p k) :
    eval Z.coeff (leftB p) =
      (drop (drop Z) - teichmuller p ((Z.coeff 0^p)^p*Z.coeff 1^p)).coeff 1 -
        (Z.coeff 0^p)^(p^2)*Z.coeff 2^p := by
  rw [leftB,map_sub,← WittVector.map_coeff,map_sub,drop_map,drop_map,map_teichmuller]
  simp only [map_mul,map_pow,z0,eval_X]
  congr 1
  let V := (teichmuller p (Z.coeff 0)^p)^p*teichmuller p (Z.coeff 1)^p
  have he := congrArg (· - truncate 2 V) (point_low Z)
  rw [← map_sub,← map_sub] at he
  exact congrArg (fun U : TruncatedWittVector p 2 k => U.coeff ⟨1,by decide⟩) he

lemma eval_rightB (Z : WittVector p k) :
    eval Z.coeff (rightB p) =
      (drop (drop Z) + teichmuller p ((Z.coeff 0^p)^p*Z.coeff 1^p) +
        carry p (Z.coeff 0^p) (Z.coeff 1+(Z.coeff 0^p)^2) (Z.coeff 1)).coeff 1 +
        (Z.coeff 0^p)^(p^2)*Z.coeff 2^p := by
  rw [rightB,map_add,← WittVector.map_coeff,map_add,map_add,drop_map,drop_map,
    map_teichmuller,eval_carry]
  simp only [map_mul,map_pow,lowU,z0,map_add,eval_X]
  congr 1
  let V := (teichmuller p (Z.coeff 0)^p)^p*teichmuller p (Z.coeff 1)^p
  let W := carry p (Z.coeff 0^p) (Z.coeff 1+(Z.coeff 0^p)^2) (Z.coeff 1)
  have he := congrArg (· + truncate 2 V + truncate 2 W) (point_low Z)
  simp only [← map_add] at he
  exact congrArg (fun U : TruncatedWittVector p 2 k => U.coeff ⟨1,by decide⟩) he

variable [CharP k p]

lemma twin_z0 : Twin p (z0 p : MP k) (z0 p) := by
  intro Z V H
  simp only [z0,map_pow,eval_X,shifted_zero H]

lemma twin_U : Twin p (X 1 : MP k) (lowU p) := by
  intro Z V H
  simp only [lowU,z0,map_add,map_pow,eval_X,shifted_one H]

lemma twin_V : Twin p (lowV p : MP k) (X 1) := by
  intro Z V H
  simp only [lowV,z0,map_sub,map_pow,eval_X,shifted_one H,shifted_zero H,add_sub_cancel_right]

lemma twin_W : Twin p (leftW p : MP k) (rightW p) := by
  intro Z V H
  rw [leftW,rightW,map_sub,map_sub,map_add,← WittVector.map_coeff,eval_carry,
    twin_V Z V H,twin_z0 Z V H]
  simp only [map_mul,map_pow,eval_X,z0,shifted_zero H]
  exact shifted_W H rfl

lemma twin_B : Twin p (leftB p : MP k) (targetB p) := by
  intro Z V H
  rw [targetB,map_add,eval_leftB,eval_rightB,shifted_zero H]
  simp only [map_pow (eval V.coeff),map_mul (eval V.coeff),lowU,z0,map_add (eval V.coeff),eval_X]
  rw [← shifted_one H]
  exact shifted_center H rfl

end ABCHeight.WittArc.Pent
