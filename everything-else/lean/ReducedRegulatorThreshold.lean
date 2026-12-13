import Mathlib.Tactic

namespace ReducedRegulatorThreshold

/-- The selected divisor p leaves the fourth power of its cofactor in the bound. -/
theorem cofactor_conductor_bound (f D x Y p z : ℕ) (hf : f = 4 * D)
    (hrow : 169 * x ^ 2 + 1 = D * Y ^ 2) (hfactor : Y = p * z) (hlarge : x ^ 3 ≤ p ^ 4) :
    f ^ 2 * x ^ 3 * z ^ 4 ≤ 16 * (169 * x ^ 2 + 1) ^ 2 := by
  calc
    f ^ 2 * x ^ 3 * z ^ 4 ≤ f ^ 2 * p ^ 4 * z ^ 4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlarge)
    _ = 16 * (169 * x ^ 2 + 1) ^ 2 := by rw [hf, hrow, hfactor]; ring

/-- A divisor of the square factor meeting the fourth-power threshold bounds the conductor. -/
theorem conductor_bound (f D x Y p : ℕ) (hf : f = 4 * D)
    (hrow : 169 * x ^ 2 + 1 = D * Y ^ 2) (hdvd : p ∣ Y) (hlarge : x ^ 3 ≤ p ^ 4) :
    f ^ 2 * x ^ 3 ≤ 16 * (169 * x ^ 2 + 1) ^ 2 := by
  have hY : 0 < Y := by
    by_contra!
    simp_all
  have hpY : p ≤ Y := Nat.le_of_dvd hY hdvd
  calc
    f ^ 2 * x ^ 3 ≤ f ^ 2 * Y ^ 4 := Nat.mul_le_mul_left _ (hlarge.trans (Nat.pow_le_pow_left hpY 4))
    _ = 16 * (169 * x ^ 2 + 1) ^ 2 := by rw [hf, hrow]; ring

/-- Dividing the integer estimate gives the exact threshold for the real ratio R/f². -/
theorem cofactor_regulator_bound (f D x Y p z : ℕ) (R : ℝ) (hx : 0 < x)
    (hf : f = 4 * D) (hrow : 169 * x ^ 2 + 1 = D * Y ^ 2)
    (hfactor : Y = p * z) (hlarge : x ^ 3 ≤ p ^ 4) (hR : R = (x : ℝ) / 29) :
    (z : ℝ) ^ 4 / (464 * (169 + 1 / (x : ℝ) ^ 2) ^ 2) ≤ R / (f : ℝ) ^ 2 := by
  have hD : 0 < D := by
    by_contra!
    simp_all
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hf' : 0 < (f : ℝ) := by
    rw [hf]
    positivity
  have hc : (f : ℝ) ^ 2 * (x : ℝ) ^ 3 * (z : ℝ) ^ 4 ≤ 16 * (169 * (x : ℝ) ^ 2 + 1) ^ 2 := by
    exact_mod_cast cofactor_conductor_bound f D x Y p z hf hrow hfactor hlarge
  calc
    (z : ℝ) ^ 4 / (464 * (169 + 1 / (x : ℝ) ^ 2) ^ 2) =
        (x : ℝ) ^ 4 * (z : ℝ) ^ 4 / (464 * (169 * (x : ℝ) ^ 2 + 1) ^ 2) := by
          field_simp
    _ ≤ (x : ℝ) / (29 * (f : ℝ) ^ 2) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linear_combination (29 * (x : ℝ)) * hc
    _ = R / (f : ℝ) ^ 2 := by rw [hR, div_div]

/-- Forgetting the cofactor gives the bound for any qualifying divisor. -/
theorem reduced_regulator_bound (f D x Y p : ℕ) (R : ℝ) (hx : 0 < x)
    (hf : f = 4 * D) (hrow : 169 * x ^ 2 + 1 = D * Y ^ 2)
    (hdvd : p ∣ Y) (hlarge : x ^ 3 ≤ p ^ 4) (hR : R = (x : ℝ) / 29) :
    1 / (464 * (169 + 1 / (x : ℝ) ^ 2) ^ 2) ≤ R / (f : ℝ) ^ 2 := by
  obtain ⟨z, hfactor⟩ := hdvd
  have hz : 1 ≤ z := by
    by_contra!
    have : z = 0 := by omega
    simp_all
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  apply le_trans _ (cofactor_regulator_bound f D x Y p z R hx hf hrow hfactor hlarge hR)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_le_pow₀ hz'

end ReducedRegulatorThreshold

#print axioms ReducedRegulatorThreshold.conductor_bound
#print axioms ReducedRegulatorThreshold.reduced_regulator_bound

#print axioms ReducedRegulatorThreshold.cofactor_conductor_bound
#print axioms ReducedRegulatorThreshold.cofactor_regulator_bound
