import WittPentSeedCost

/-! # Cancellation of the leading terms in each of the two ratios -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open MvPolynomial
variable {k : Type*} [Field k] {p a b : ℕ} {R S : MP k}

lemma Cost.gap_square (hR : Cost p a R) (hS : Cost p a S) (hg : Cost p b (R-S)) :
    Cost p (b+a) (R^2-S^2) := by
  rw [show R^2-S^2 = (R-S)*(R+S) by ring]
  exact hg.mul (hR.add hS)

lemma Cost.gap_cube (hR : Cost p a R) (hS : Cost p a S) (hg : Cost p b (R-S)) :
    Cost p (b+(a+a)) (R^3-S^3) := by
  rw [show R^3-S^3 = (R-S)*(R*R+R*S+S*S) by ring]
  exact hg.mul (((hR.mul hR).add (hR.mul hS)).add (hS.mul hS))

lemma lowU_pow (p : ℕ) : Cost p (2*p) ((lowU p : MP k)^p) := (cost_lowU _).pow _

lemma lowX_pow (p : ℕ) : Cost p p ((X 1 : MP k)^p) := ((cost_one _).pow _).mono (by omega)

lemma z_mul (p i : ℕ) : Cost p i ((z0 p : MP k)^i) := ((cost_z _).pow _).mono (by omega)

lemma z_one_pow (p : ℕ) : Cost p (2*p) ((z0 p : MP k)^p*X 1^p) :=
  ((z_mul _ _).mul (lowX_pow _)).mono (by omega)

lemma gap_W_square (p : ℕ) :
    Cost p (3*p) ((rightW p : MP k)^2-(z0 p ^p*X 1^p)^2) :=
  ((cost_rightW _).gap_square (z_one_pow _) (gap_rightW _)).mono (by omega)

variable [Fact p.Prime] [CharP k p] [Infinite k]

lemma gap_R_square :
    Cost p (5*p) ((inv p 2 : MP k)^2-(z0 p)^(6*p)) := by
  have hh := cost_inv_two.gap_square (z_mul (k := k) p (3*p)) gap_inv_two
  rw [← pow_mul,show 3*p*2 = 6*p by omega] at hh
  exact hh.mono (by omega)

lemma gap_first_L :
    Cost p (5*p) ((inv p 2 : MP k)^2-1*(lowU p ^p)^3) := by
  have hh := (lowU_pow p).gap_cube (z_mul (k := k) p (2*p)) gap_lowU
  rw [← pow_mul (z0 p),show 2*p*3 = 6*p by omega] at hh
  rw [one_mul,← sub_sub_sub_cancel_right _ _ (z0 p ^(6*p))]
  exact gap_R_square.sub (hh.mono (by omega))

lemma gap_center_L :
    Cost p (5*p) ((rightW p : MP k)^3-inv p 2*(X 1^p)^3) := by
  have hh := (cost_rightW p).gap_cube (z_one_pow (k := k) p) (gap_rightW _)
  rw [mul_pow,← pow_mul (z0 p),show p*3=3*p by omega] at hh
  rw [← sub_sub_sub_cancel_right _ _ (z0 p ^(3*p)*(X 1^p)^3),← sub_mul]
  exact (hh.mono (by omega)).sub ((gap_inv_two.mul ((lowX_pow _).pow _)).mono (by omega))

lemma gap_first_ratio :
    Cost p (2*p) ((inv p 2 : MP k) - lowU p ^p*z0 p ^p) := by
  have he : z0 p ^(3*p) = (z0 p : MP k)^(2*p)*z0 p ^p := by
    rw [← pow_add,show 2*p+p=3*p by omega]
  rw [← sub_sub_sub_cancel_right _ _ (z0 p ^(3*p))]
  apply gap_inv_two.sub
  rw [he,← sub_mul]
  exact (gap_lowU.mul (z_mul _ _)).mono (by omega)

omit [Infinite k] in
lemma gap_center_ratio (p : ℕ) :
    Cost p p ((rightW p : MP k) - X 1^p*z0 p ^p) := by
  rw [mul_comm (X 1 ^ p)]
  exact gap_rightW _

end ABCHeight.WittArc.Pent
