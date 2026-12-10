import Mathlib

namespace PellDigitCurves

/-- The residue of twice the integer part of a Pell continued fraction,
after replacing CD by a representative modulo its continuant P. -/
theorem twice_floor_remainder {A : Type*} [CommRing A] (P D C t d L R : A)
    (hdet : P*C - D^2 = 1) (hrow : 2*t*D + C = P*d)
    (hrem : C*D = P*L + R) :
    2*t - R = P*(2*t*C - D*d + L) := by
  linear_combination -2*t*hdet - D*hrow + hrem

/-- A polynomial representative also gives a second-order lift. -/
theorem lifted_coefficient {A : Type*} [CommRing A] (P D C L R : A)
    (hdet : P*C - D^2 = 1) (hrem : C*D = P*L + R) :
    C + D*R = P*(C^2 - D*L) := by
  linear_combination -C*hdet - D*hrem

/-- A bounded-denominator algebraic number in a quadratic field cannot
have arbitrarily small norm unless one of its conjugates vanishes. -/
theorem small_quadratic_norm {h e e' : ℝ} (hh : h ≠ 0) (n : ℤ)
    (heq : h^2 * e * e' = (n : ℝ)) (hsmall : |h^2 * e * e'| < 1) :
    e = 0 ∨ e' = 0 := by
  rw [heq, abs_lt] at hsmall
  have hlo : -1 < n := by exact_mod_cast hsmall.1
  have hhi : n < 1 := by exact_mod_cast hsmall.2
  obtain rfl : n = 0 := by omega
  simpa [mul_assoc, hh] using heq

end PellDigitCurves
