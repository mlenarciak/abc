import WittPentMiddle

/-! # The mixed interpolation target and an intermediate polynomial -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector
variable {k : Type*} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {Z X : WittVector p k} {z : k}

lemma shifted_W (H : Z = X+(p : WittVector p k)*Z*X) (hz : z=X.coeff 0^p) :
    Z.coeff 2 - z^p * Z.coeff 1^p - (carry p z (Z.coeff 1) (X.coeff 1)).coeff 0 =
      X.coeff 2 + z^p * X.coeff 1^p := by
  have he := congrArg (WittVector.constantCoeff : WittVector p k →+* k) (shifted_second H hz)
  rw [map_sub,map_add,map_add,map_add] at he
  change _ - z^p*Z.coeff 1^p =
    X.coeff 2+z^p*X.coeff 1^p+(carry p z (Z.coeff 1) (X.coeff 1)).coeff 0+0 at he
  rw [add_zero] at he
  exact sub_eq_of_eq_add he

lemma shifted_center (H : Z = X+(p : WittVector p k)*Z*X) (hz : z=X.coeff 0^p) :
    (drop (drop Z) - teichmuller p (z^p*Z.coeff 1^p)).coeff 1-z^(p^2)*Z.coeff 2^p =
      (drop (drop X) + teichmuller p (z^p*X.coeff 1^p) +
        carry p z (Z.coeff 1) (X.coeff 1)).coeff 1+
        z^(p^2)*X.coeff 2^p+(Z.coeff 1*X.coeff 1)^(p^2) := by
  rw [shifted_second H hz, add_v_one,add_coeff_zero,mul_coeff_zero,teichmuller_coeff_zero,
    coeff_frobenius_charP,add_coeff_zero,add_pow_char,coeff_frobenius_charP,
    coeff_frobenius_charP,mul_coeff_zero]
  simp only [drop_coeff, sq p, pow_mul]
  ring

end ABCHeight.WittArc.Pent
