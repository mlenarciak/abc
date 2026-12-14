import WittPentSeeds

/-! # The two degree bounds of the basic polynomial pairs -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector MvPolynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

lemma cost_leftB : Cost p (2*p^2) (leftB p : MP k) := by
  have h := ((drop_point_small p k).mono (by nlinarith : p^2 ≤ p*(2*p))).sub
    (Box.teich (cost_zp_one p)) 1
  rw [pow_one,show p*(2*p)*p=p*(2*p^2) by ring] at h
  exact Cost.sub h (cost_zp_two _)

lemma cost_rightB : Cost p (2*p^2) (rightB p : MP k) := by
  have h := (((drop_point_small p k).mono (by nlinarith : p^2 ≤ p*(2*p))).add
    (Box.teich (cost_zp_one p))).add
    (carry_small (cost_lowU p) ((cost_one p).mono (by decide : 1 ≤ 2))) 1
  rw [pow_one,show p*(2*p)*p=p*(2*p^2) by ring] at h
  exact Cost.add h (cost_zp_two _)

lemma cost_targetB : Cost p (3*p^2) (targetB p : MP k) := by
  refine (cost_rightB.mono (by omega)).add ?_
  exact ((cost_lowU _).mul (cost_one _)).pow _

lemma targetB_gap :
    Cost p (2*p^2) ((targetB p : MP k) - ((z0 p)^2 * X 1)^(p^2)) := by
  have he : (lowU p * X 1 : MP k)^(p^2) =
      (X 1*X 1)^(p^2) + (z0 p ^2*X 1)^(p^2) := by
    rw [lowU,add_mul,add_pow_char_pow]
  rw [targetB,he,← add_assoc,add_sub_cancel_right]
  exact cost_rightB.add (((cost_one _).mul (cost_one _)).pow _)

lemma cost_inv_two : Cost p (3*p) (inv p 2 : MP k) := by
  rw [Cost,show p*(3*p) = (2+1)*p^2 by ring]
  exact inv_bound (by decide)

lemma cost_inv_three : Cost p (4*p^2) (inv p 3 : MP k) := by
  rw [Cost,show p*(4*p^2) = (3+1)*p^3 by ring]
  exact inv_bound (by decide)

lemma gap_inv_two : Cost p (2*p) ((inv p 2 : MP k) - (z0 p)^(3*p)) := by
  rw [Cost,z0,← pow_mul,show p*(3*p) = (2+1)*p^2 by ring, show p*(2*p)=2*p^2 by ring]
  exact inv_gap (by decide)

lemma gap_inv_three : Cost p (3*p^2) ((inv p 3 : MP k) - (z0 p)^(4*p^2)) := by
  rw [Cost,z0,← pow_mul,show p*(4*p^2) = (3+1)*p^3 by ring,show p*(3*p^2)=3*p^3 by ring]
  exact inv_gap (by decide)

omit [Infinite k] in
lemma gap_lowU : Cost p p (((lowU p : MP k)^p) - z0 p ^(2*p)) := by
  rw [lowU,add_pow_char,← pow_mul,add_sub_cancel_right]
  exact ((cost_one _).pow _).mono (by omega)

omit [Infinite k] [CharP k p] [Fact p.Prime] in
lemma gap_rightW (p : ℕ) :
    Cost p p ((rightW p : MP k) - z0 p ^p * X 1 ^p) := by
  rw [rightW,add_sub_cancel_right]
  exact cost_two _

end ABCHeight.WittArc.Pent
