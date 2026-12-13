import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Real inequalities for the first remainder of a negative Pell radicand. -/
namespace FirstPellRemainder

/-- Distinct conjugates in the integer-coordinate order are separated by twice
the square root of the radicand. -/
theorem conjugate_separation (a c : ℤ) (m : ℝ) (hc : c ≠ 0) :
    2 * Real.sqrt m ≤
      |((a : ℝ) + (c : ℝ) * Real.sqrt m) - ((a : ℝ) - (c : ℝ) * Real.sqrt m)| := by
  have hc' : (1 : ℝ) ≤ |(c : ℝ)| := by
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_nonpos (by exact_mod_cast h.le : (c : ℝ) ≤ 0)]
      exact_mod_cast (show 1 ≤ -c by omega)
    · rw [abs_of_nonneg (by exact_mod_cast h.le : 0 ≤ (c : ℝ))]
      exact_mod_cast (show 1 ≤ c by omega)
  rw [show (a : ℝ) + c * Real.sqrt m - (a - c * Real.sqrt m) =
      (c : ℝ) * (2 * Real.sqrt m) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt m)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc') (Real.sqrt_nonneg m)]

/-- A negative norm excludes a rational balanced element. -/
theorem nonzero_of_negative_norm (a c m : ℤ) (h : a^2 - m*c^2 < 0) : c ≠ 0 := by
  intro hc
  subst c
  nlinarith [sq_nonneg a]

/-- The nearest exponent is n = j+1. Both conjugates have size at most
√(d^n γ); clearing γ² = v²/d leaves precisely 2n−1 in the power. -/
theorem nearest_power (m d γ v z z' : ℝ) (j : ℕ)
    (hm : 0 ≤ m) (hd : 0 < d) (hg : 0 ≤ γ)
    (hgamma : d*γ^2 = v^2)
    (hsep : 2 * Real.sqrt m ≤ |z-z'|)
    (hz : |z| ≤ Real.sqrt (d^(j+1)*γ))
    (hz' : |z'| ≤ Real.sqrt (d^(j+1)*γ)) :
    m^2 ≤ d^(2*j+1)*v^2 := by
  have hs : Real.sqrt m ≤ Real.sqrt (d^(j+1)*γ) := by
    linarith [abs_sub z z']
  have hm' : m ≤ d^(j+1)*γ := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg m) hs 2
    simpa only [Real.sq_sqrt hm, Real.sq_sqrt (mul_nonneg (pow_nonneg hd.le _) hg)] using hh
  calc
    m^2 ≤ (d^(j+1)*γ)^2 := pow_le_pow_left₀ hm hm' 2
    _ = d^(2*j+1)*(d*γ^2) := by
      rw [mul_pow, pow_succ, ← pow_mul]
      ring_nf
    _ = d^(2*j+1)*v^2 := by rw [hgamma]

/-- v = a+√m is less than C√m. Taking C=2 below a square root and C=3
above it supplies the constants 4 and 9 respectively. -/
theorem square_cutoff (m v C B : ℝ) (hm : 0 < m) (hC : 0 < C) (hB : 0 ≤ B)
    (hv : 0 ≤ v) (hu : v < C*Real.sqrt m) (hp : m^2 ≤ B*v^2) : m/C^2 < B := by
  have hB' : 0 < B := by
    by_contra! h
    have : B = 0 := le_antisymm h hB
    rw [this, zero_mul] at hp
    nlinarith [sq_pos_of_pos hm]
  have hs := pow_lt_pow_left₀ hu hv (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, Real.sq_sqrt hm.le] at hs
  apply (div_lt_iff₀ (sq_pos_of_pos hC)).2
  have hprod := mul_lt_mul_of_pos_left hs hB'
  apply (mul_lt_mul_iff_left₀ hm).mp
  nlinarith only [hp, hprod]

/-- Convert the nearest-integer inequality to the form used in log_transfer. -/
theorem nearest_log (j : ℕ) (e γ : ℝ) (hg : 1 < γ)
    (h : (j : ℝ) + 1 - 1/2 ≤ Real.log e / Real.log γ) :
    ((2*j+1 : ℕ) : ℝ) * Real.log γ ≤ 2 * Real.log e := by
  have hn := (le_div_iff₀ (Real.log_pos hg)).mp h
  push_cast
  linarith

/-- The lower estimate on γ² supplies the second logarithmic inequality. -/
theorem log_gamma (m d γ : ℝ) (hm : 0 < m) (hd : 0 < d) (hg : 0 < γ)
    (h : m ≤ d*γ^2) : Real.log m - Real.log d ≤ 2 * Real.log γ := by
  have hl := Real.log_le_log hm h
  rw [Real.log_mul hd.ne' (pow_pos hg 2).ne', Real.log_pow] at hl
  push_cast at hl
  linarith

/-- Transfer a strict power bound through the upper nearest-exponent bound. -/
theorem log_transfer (m d e γ K : ℝ) (k : ℕ)
    (hm : 0 < m) (hK : 0 < K) (hd : 1 < d) (hg : 1 < γ)
    (hpow : m / K < d^k)
    (hnear : (k : ℝ) * Real.log γ ≤ 2 * Real.log e) :
    Real.log (m / K) * Real.log γ < 2 * Real.log e * Real.log d := by
  have hp := Real.log_lt_log (by positivity : 0 < m / K) hpow
  rw [Real.log_pow] at hp
  have h₁ := mul_lt_mul_of_pos_right hp (Real.log_pos hg)
  have h₂ := mul_le_mul_of_nonneg_right hnear (Real.log_pos hd).le
  linarith only [h₁, h₂]

/-- Isolate the logarithm of the first remainder. -/
theorem optimized_log (m d e γ K : ℝ) (hK : 0 < K) (hm : K < m) (he : 1 < e)
    (h₁ : Real.log (m / K) * Real.log γ < 2 * Real.log e * Real.log d)
    (h₂ : Real.log m - Real.log d ≤ 2 * Real.log γ) :
    Real.log (m / K) * Real.log m / (4 * Real.log e + Real.log (m / K)) <
      Real.log d := by
  have hpos := Real.log_pos (show 1 < m / K by simpa using (lt_div_iff₀ hK).2 (by simpa using hm))
  apply (div_lt_iff₀ (by linarith [Real.log_pos he] :
    0 < 4 * Real.log e + Real.log (m / K))).2
  have h₃ := mul_le_mul_of_nonneg_left h₂ hpos.le
  nlinarith only [h₁, h₃]

end FirstPellRemainder

namespace PellInnerWord

/-- The commutation relation for the symmetric block and the Pell
integrality relation give the multiplier times the off-diagonal entry. -/
theorem multiplier_product (t u v w p D C d : ℤ)
    (hcomm : (u - w) * D = v * (p - C)) (hrow : 2 * t * D + C = p * d) :
    (2 * t * v - u + w) * D = p * v * (d - 1) := by
  linear_combination v * hrow - hcomm

/-- The determinant supplies an explicit integer quotient of the multiplier by p. -/
theorem multiplier_quotient (M p D C v d : ℤ)
    (hdet : p * C - D ^ 2 = 1) (hprod : M * D = p * v * (d - 1)) :
    M = p * (M * C - v * (d - 1) * D) := by
  linear_combination -M * hdet - D * hprod

theorem multiplier_ne_zero (M p D v d : ℤ) (hp : 0 < p) (hv : 0 < v) (hd : 1 < d)
    (hprod : M * D = p * v * (d - 1)) : M ≠ 0 := by
  intro h
  rw [h, zero_mul] at hprod
  exact (ne_of_gt (mul_pos (mul_pos hp hv) (sub_pos.mpr hd))) hprod.symm

/-- For at least two copies, u² ≤ p and the multiplier bound force p ≤ (2t+1)². -/
theorem denominator_bound (p t u : ℕ) (hblock : u ^ 2 ≤ p) (hmul : p ≤ (2*t+1)*u) :
    p ≤ (2*t+1)^2 := by
  have hu : u ≤ 2*t+1 := by
    by_contra! h
    have hu_pos : 0 < u := by omega
    nlinarith only [hblock, hmul, mul_lt_mul_of_pos_right h hu_pos]
  calc
    p ≤ (2*t+1)*u := hmul
    _ ≤ (2*t+1)*(2*t+1) := Nat.mul_le_mul_left _ hu
    _ = (2*t+1)^2 := (sq _).symm

end PellInnerWord

namespace PellMirroredWord

/-- Every alternating form in two variables scales by the determinant. -/
theorem alternating_form (a b c d E : ℤ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, E; -E, 0] *
      (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℤ).transpose =
      !![0, (a*d-b*c)*E; -((a*d-b*c)*E), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The off-diagonal commutator entry records the error in the integral relation. -/
theorem residual_relation (t u v w z p D C d : ℤ) (hrow : 2*t*D+C = p*d) :
    (2*t*v-u+z)*D + ((u-z)*D+v*C-w*p) = p*(v*d-w) := by
  linear_combination v * hrow

/-- The norm of the multiplier and the residual has an explicit quotient by p. -/
theorem norm_quotient (M E p D C k : ℤ) (hdet : p*C-D^2=1)
    (hrow : M*D+E=p*k) :
    M^2+E^2 = p*(C*M^2-2*k*M*D+p*k^2) := by
  have hE : E = p*k-M*D := by linarith only [hrow]
  rw [hE]
  linear_combination -M^2 * hdet

end PellMirroredWord
