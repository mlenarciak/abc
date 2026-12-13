import Mathlib.Tactic

namespace OddPrimeSupport

/-- If b is killed by the power k and -1 also is, an entire cyclic
orbit a*b^n avoids square roots of -1 whenever (a^k)^2 differs from 1. -/
theorem avoids_neg_one {R : Type*} [CommRing R] (a b : R) (k n : ℕ)
    (hb : b^k = 1) (hm : (-1 : R)^k = 1) (ha : (a^k)^2 ≠ 1) :
    a^2*(b^n)^2+1 ≠ 0 := by
  intro h
  have e : a^2*(b^n)^2 = -1 := eq_neg_of_add_eq_zero_left h
  have pow_swap (z : R) (i j : ℕ) : (z^i)^j = (z^j)^i := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have hk := congrArg (fun z : R => z^k) e
  change (a^2*(b^n)^2)^k = (-1 : R)^k at hk
  rw [mul_pow, pow_swap a 2 k, pow_swap (b^n) 2 k, pow_swap b n k, hb,
    one_pow, one_pow, mul_one, hm] at hk
  exact ha hk

abbrev K := ZMod 157

theorem residues : (29 : K)^52 = 1 ∧ (13 : K)^52 = 144 ∧ (144 : K)^2 ≠ 1 := by
  decide +kernel

theorem polynomial_root : ((13 : K)*29^227)^2*35^512+1 = 0 := by decide +kernel

theorem all_exponents (n : ℕ) : (13 : K)^2*(29^n)^2+1 ≠ 0 := by
  apply avoids_neg_one 13 29 52 n residues.1
  · norm_num
  · rw [residues.2.1]
    exact residues.2.2

theorem progression (j : ℕ) : (13 : K)^2*(29^(227+256*j))^2+1 ≠ 0 :=
  all_exponents _

theorem density_arithmetic : (10923 : ℚ)/65536*(8/9) = 3641/24576 := by norm_num

/-- A square hit at a cubic input exhibits a cube root of the coefficient. -/
theorem cube_coefficient {R : Type*} [CommRing R] {a w : R}
    (hit : 1 + a^2*(w^3)^2 = 0) : (-a*w^2)^3 = a := by
  linear_combination -a * hit

theorem cube_exponent_iff (j : ℕ) : 3 ∣ 227 + 256*j ↔ j % 3 = 1 := by omega

theorem cube_density_arithmetic : (10923 : ℚ)/65536*(2/3) = 3641/32768 := by norm_num

end OddPrimeSupport

#print axioms OddPrimeSupport.avoids_neg_one
#print axioms OddPrimeSupport.residues
#print axioms OddPrimeSupport.polynomial_root
#print axioms OddPrimeSupport.progression
#print axioms OddPrimeSupport.density_arithmetic

#print axioms OddPrimeSupport.cube_coefficient
#print axioms OddPrimeSupport.cube_exponent_iff
#print axioms OddPrimeSupport.cube_density_arithmetic
