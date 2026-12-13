import Mathlib

/-! Elementary arithmetic and polynomial inputs for the fixed-curve argument.
The integral unit variable is nonzero. Its finite prime support enters the
external Siegel–Mahler argument, not the divisibility lemmas below. -/

namespace SUnitSquareCurves

theorem coprime_of_square_divisor (u y : ℤ) (h : y ^ 2 ∣ u ^ 2 + 1) :
    IsCoprime y u := by
  obtain ⟨m, hm⟩ := h
  exact ⟨y*m, -u, by linear_combination -hm⟩

/-- A fixed rational monomial relation bounds even the whole power of the
integer divisor by the numerator. The exponent of u may have either sign. -/
theorem power_dvd_numerator (u y A B : ℤ) (n : ℕ) (k : ℤ)
    (hu : u ≠ 0) (hB : B ≠ 0) (hrow : y ^ 2 ∣ u ^ 2 + 1)
    (hrel : (y : ℚ)^n = (A : ℚ)/B * (u : ℚ)^k) : y^n ∣ A := by
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  cases k with
  | ofNat j =>
    change (y : ℚ)^n = (A : ℚ)/B * (u : ℚ)^(j : ℤ) at hrel
    rw [zpow_natCast] at hrel
    have hh : y^n * B = A * u^j := by
      exact_mod_cast (show (y : ℚ)^n * B = A * (u : ℚ)^j by
        rw [hrel]
        field_simp)
    have hc : IsCoprime (y^n) (u^j) := (coprime_of_square_divisor u y hrow).pow_left.pow_right
    apply hc.dvd_of_dvd_mul_right
    exact ⟨B, hh.symm⟩
  | negSucc j =>
    rw [zpow_negSucc] at hrel
    have hh : y^n * (B * u^(j+1)) = A := by
      exact_mod_cast (show (y : ℚ)^n * (B * (u : ℚ)^(j+1)) = A by
        rw [hrel]
        field_simp)
    exact ⟨B*u^(j+1), hh.symm⟩

theorem power_height_bound (u y A B : ℤ) (n : ℕ) (k : ℤ)
    (hu : u ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hrow : y^2 ∣ u^2+1)
    (hrel : (y : ℚ)^n = (A : ℚ)/B * (u : ℚ)^k) :
    y.natAbs^n ≤ A.natAbs := by
  have h := Int.natAbs_dvd_natAbs.mpr (power_dvd_numerator u y A B n k hu hB hrow hrel)
  simpa only [Int.natAbs_pow] using Nat.le_of_dvd (Int.natAbs_pos.mpr hA) h

open Polynomial in
/-- Over any characteristic-zero field the torus pullback of U²+1 along
U=cX^d has no multiple roots, including after extending the field. -/
theorem torus_pullback_separable {K : Type*} [Field K] [CharZero K]
    (c : K) (hc : c ≠ 0) (d : ℕ) (hd : 0 < d) :
    ((C c * X^d)^2 + 1).Separable := by
  have hs := separable_X_pow_sub_C (n := d*2) (-(c^2)⁻¹)
    (by exact_mod_cast Nat.mul_ne_zero hd.ne' (by decide : 2 ≠ 0)) (by simp [hc])
  have he : (C c * X^d)^2 + 1 =
      C (c^2) * (X^(d*2) - C (-(c^2)⁻¹)) := by
    have hone : C (c^2) * C ((c^2)⁻¹) = (1 : K[X]) := by
      rw [← map_mul]
      simp [hc]
    rw [map_neg, sub_neg_eq_add, mul_add, hone, mul_pow, ← pow_mul, map_pow]
  rw [he]
  exact Separable.unit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hc)).map C) hs

end SUnitSquareCurves
