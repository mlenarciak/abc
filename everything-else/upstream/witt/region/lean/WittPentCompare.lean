import WittPentLeads

/-! # The uncorrected cleared numerators agree to a full block -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open MvPolynomial
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

lemma first_compare : Cost p (6*p^2-p^2)
    (((lowU p : MP k)^p)^p*inv p 3-(inv p 2)^(2*p)) := by
  let z : MP k := z0 p
  let U : MP k := lowU p ^p
  let R : MP k := inv p 2
  let B : MP k := inv p 3
  have he : U^p*B-R^(2*p) = U^p*(B-z^(4*p^2)) +
      (U-z^(2*p))^p*z^(4*p^2) - (R^2-z^(6*p))^p := by
    rw [sub_pow_char,sub_pow_char,← pow_mul R,← pow_mul z,← pow_mul z,
      show 2*p*p=2*p^2 by ring,show 6*p*p=6*p^2 by ring,
      show 6*p^2=2*p^2+4*p^2 by omega,pow_add z (2*p^2)]
    ring
  change Cost p _ (U^p*B-R^(2*p))
  rw [he,show 6*p^2-p^2=5*p^2 by omega]
  apply Cost.sub
  · apply Cost.add
    · exact (((lowU_pow _).pow _).mul gap_inv_three).mono (le_of_eq (by ring))
    · exact ((gap_lowU.pow _).mul (z_mul _ _)).mono (le_of_eq (by ring))
  · exact (gap_R_square.pow _).mono (le_of_eq (by ring))

lemma center_compare : Cost p (4*p^2-p^2)
    (((X 1 : MP k)^p)^p*targetB p-(rightW p)^(2*p)) := by
  let z : MP k := z0 p
  let V : MP k := X 1
  let W : MP k := rightW p
  let B : MP k := targetB p
  have he : (V^p)^p*B-W^(2*p) = (V^p)^p*(B-(z^2*V)^(p^2)) -
      (W^2-(z^p*V^p)^2)^p := by
    rw [sub_pow_char,← pow_mul W,← pow_mul (z^p*V^p),mul_pow (z^p) (V^p),← pow_mul z,
      ← pow_mul V,← pow_mul V]
    ring
  change Cost p _ ((V^p)^p*B-W^(2*p))
  rw [he,show 4*p^2-p^2=3*p^2 by omega]
  exact ((((lowX_pow _).pow _).mul targetB_gap).mono (le_of_eq (by ring))).sub
    (((gap_W_square _).pow _).mono (le_of_eq (by ring)))

end ABCHeight.WittArc.Pent
