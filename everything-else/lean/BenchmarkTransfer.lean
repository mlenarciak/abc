import PrimeFactorABC
import TwoNormsBenchmark

/-!
Sharp transfer at a single integer triple for each exponent b.
Here x = 29^b, F = 169 x² + 1 and R is the radical of (F − 1) F.
-/
namespace TwoNorms.Benchmark
open UniqueFactorizationMonoid

def A (b : ℕ) := (13 * 29 ^ b) ^ 2
noncomputable def R (b : ℕ) := radical (A b * 1 * F b)

theorem triple_sum (b : ℕ) : A b + 1 = F b := by unfold A F; ring
theorem A_pos (b : ℕ) : 0 < A b := by unfold A; positivity
theorem F_pos (b : ℕ) : 0 < F b := by unfold F; positivity
theorem R_pos (b : ℕ) : 0 < R b := Nat.radical_pos _

theorem upper_F (b : ℕ) : F b ≤ 170 * (29 ^ b)^2 := by
  have hx : 0 < (29 ^ b : ℕ)^2 := by positivity
  unfold F
  omega

theorem radical_charge {b h : ℕ} (hh : h^2 ∣ F b) : h * R b ≤ 377 * F b := by
  have ha : radical (A b * 1) ≤ 377 := by
    unfold A
    rw [mul_one, radical_pow _ (by decide : 2 ≠ 0)]
    simpa only [mul_one] using radical_le b
  calc
    _ ≤ h * (radical (A b * 1) * radical (F b)) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) radical_mul_dvd)
    _ = radical (A b * 1) * (h * radical (F b)) := by ring
    _ ≤ _ := Nat.mul_le_mul ha (square_charge (F_pos b) hh)

/-- Exact cancellation using only the two defining conditions of a hit. -/
theorem hit_radical {b h : ℕ} (hh : Hits b h) :
    29 ^ b * R b ^ 4 ≤ 170 * 377 ^ 4 * F b ^ 3 := by
  let x : ℕ := 29 ^ b
  apply le_of_mul_le_mul_left _ (show 0 < x ^ 2 by dsimp [x]; positivity)
  calc
    _ = x ^ 3 * R b ^ 4 := by dsimp [x]; ring
    _ ≤ h ^ 4 * R b ^ 4 := Nat.mul_le_mul_right _ hh.2
    _ = (h * R b) ^ 4 := (mul_pow ..).symm
    _ ≤ (377 * F b) ^ 4 := Nat.pow_le_pow_left (radical_charge hh.1) _
    _ = F b * (377 ^ 4 * F b ^ 3) := by ring
    _ ≤ 170 * x ^ 2 * (377 ^ 4 * F b ^ 3) := Nat.mul_le_mul_right _ (upper_F b)
    _ = _ := by ring

/-- A multiplier at the single exponent 4/3 gives an explicit bound for x.
The multiplier is only needed on this one triple. -/
theorem hit_bound {b h : ℕ} (hh : Hits b h) {K : ℝ}
    (hK : (F b : ℝ) ≤ K * (R b : ℝ) ^ (1 + 1 / 3 : ℝ)) :
    (29 : ℝ) ^ b ≤ 170 * 377 ^ 4 * K ^ 3 := by
  have hR : 0 < (R b : ℝ) := by exact_mod_cast R_pos b
  have hF : 0 < (F b : ℝ) := by exact_mod_cast F_pos b
  have h3 : (F b : ℝ) ^ 3 ≤ K ^ 3 * (R b : ℝ) ^ 4 := by
    have H := pow_le_pow_left₀ hF.le hK 3
    rw [mul_pow, ← Real.rpow_natCast ((R b : ℝ) ^ (1 + 1 / 3 : ℝ)) 3,
      ← Real.rpow_mul hR.le] at H
    norm_num at H
    exact H
  apply le_of_mul_le_mul_right _ (show 0 < (R b : ℝ) ^ 4 by positivity)
  calc
    _ ≤ 170 * 377 ^ 4 * (F b : ℝ) ^ 3 := by exact_mod_cast hit_radical hh
    _ ≤ 170 * 377 ^ 4 * (K ^ 3 * (R b : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- Every square divisor is covered. No primality or progression is required. -/
theorem finite_of_uniform (h : PrimeFactorABC.Uniform) :
    {b : ℕ | ∃ d, Hits b d}.Finite :=
  benchmark_of_integer (PrimeFactorABC.classicalABC h)

#print axioms hit_radical
#print axioms hit_bound
#print axioms finite_of_uniform

end TwoNorms.Benchmark
