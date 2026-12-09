import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas

namespace MovingPrimeQuarter

/-- The auxiliary polynomial for the seventh power of z − 1. -/
def auxiliaryPolynomial {R : Type*} [CommRing R] (z m : R) : R :=
  -m ^ 3 - 112 * m ^ 2 * z + 28 * m ^ 2 - 224 * m * z + 210 * m +
    7 * z ^ 2 - 48 * z + 140

/-- The factorization holds over every commutative ring, including the polynomial ring. -/
theorem auxiliary_factorization {R : Type*} [CommRing R] (z m : R) :
    z ^ 6 * auxiliaryPolynomial z m - (z - 1) ^ 7 * (7 * z + 1) =
      (z ^ 2 * m - 1) * (-m ^ 2 * z ^ 4 + m * (-112 * z ^ 5 + 28 * z ^ 4 - z ^ 2)
        - 224 * z ^ 5 + 210 * z ^ 4 - 112 * z ^ 3 + 28 * z ^ 2 - 1) := by
  unfold auxiliaryPolynomial
  ring

theorem row_divides_difference (z m : ℤ) :
    z ^ 2 * m - 1 ∣ z ^ 6 * auxiliaryPolynomial z m - (z - 1) ^ 7 * (7 * z + 1) := by
  rw [auxiliary_factorization]
  exact dvd_mul_right _ _

/-- A common divisor of the row and the contact term divides the auxiliary value.
Coprimality with z already follows from the row equation. -/
theorem common_divisor_dvd_auxiliary (d z m : ℤ) (hrow : d ∣ z ^ 2 * m - 1)
    (hcontact : d ∣ (z - 1) ^ 7 * (7 * z + 1)) : d ∣ auxiliaryPolynomial z m := by
  have hc : IsCoprime (z ^ 2 * m - 1) z := ⟨-1, z * m, by ring⟩
  have hd : IsCoprime d z := hc.of_isCoprime_of_dvd_left hrow
  apply hd.pow_right.dvd_of_dvd_mul_left (y := z ^ 6)
  have he := hrow.trans (row_divides_difference z m)
  simpa only [sub_add_cancel] using dvd_add he hcontact

theorem seventh_power_dvd_auxiliary (t z m : ℤ) (ht : t ∣ z - 1)
    (hrow : t ^ 7 ∣ z ^ 2 * m - 1) : t ^ 7 ∣ auxiliaryPolynomial z m := by
  apply common_divisor_dvd_auxiliary _ _ _ hrow
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht 7) _

/-- Parity gives a nonzero auxiliary value for an odd moving prime and an even cofactor. -/
theorem auxiliary_odd (z m : ℤ) (hz : Odd z) (hm : Even m) : Odd (auxiliaryPolynomial z m) := by
  obtain ⟨k, hk⟩ := hm
  obtain ⟨j, hj⟩ := hz.pow (n := 2)
  refine ⟨k * (-m ^ 2 - 112 * m * z + 28 * m - 224 * z + 210) +
    3 * z ^ 2 + j - 24 * z + 70, ?_⟩
  unfold auxiliaryPolynomial
  linear_combination (-m ^ 2 - 112 * m * z + 28 * m - 224 * z + 210) * hk + hj

end MovingPrimeQuarter

#print axioms MovingPrimeQuarter.auxiliary_factorization
#print axioms MovingPrimeQuarter.row_divides_difference
#print axioms MovingPrimeQuarter.common_divisor_dvd_auxiliary
#print axioms MovingPrimeQuarter.seventh_power_dvd_auxiliary
#print axioms MovingPrimeQuarter.auxiliary_odd
