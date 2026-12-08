import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Identities

/-! An integer seed in the 11-adic branch of the third linear mark, at every prescribed depth. -/

namespace FirstLinearHensel
open Polynomial
noncomputable section

/-- Signed coordinates of the third slope on the affine chart with denominator one. -/
def numerator : ℤ[X] := X * (X ^ 8 - 6 * X ^ 4 - 3)
def denominator : ℤ[X] := 3 * X ^ 8 + 6 * X ^ 4 - 1
def hit : ℤ[X] := numerator + denominator

/-- Initial linear and quartic factors and the three other linear factors at index three. -/
def otherFactors : ℤ[X] :=
  X * (X ^ 2 - 1) * (X ^ 4 + 1) * numerator * denominator * (numerator - denominator)

private theorem values_at_two : hit.eval 2 = 1177 ∧ hit.derivative.eval 2 = 5085 := by
  norm_num [hit, numerator, denominator, derivative_mul, derivative_X_pow]

private theorem lift_to_power (c : ℤ) (hc : 11 ∣ c) (j : ℕ) :
    ∃ t : ℤ, 6 ∣ t - 1 ∧ 11 ∣ t - 2 ∧ 11 ^ j ∣ hit.eval t - c := by
  induction j with
  | zero => exact ⟨13, by decide, by decide, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht6, ht11, hj⟩ := ih
    let h := hit.eval t - c
    have h11 : 11 ∣ h := by
      have hd := ht11.trans (sub_dvd_eval_sub t 2 hit)
      rw [values_at_two.1] at hd
      dsimp [h]
      omega
    have hd := ht11.trans (sub_dvd_eval_sub t 2 hit.derivative)
    rw [values_at_two.2] at hd
    have hz : 11 ∣ 1 - 48 * hit.derivative.eval t := by omega
    obtain ⟨k, hk⟩ := hit.binomExpansion t (-48 * h)
    refine ⟨t + -48 * h, by omega, by omega, ?_⟩
    have hcoef : 11 ∣ (1 - 48 * hit.derivative.eval t) + 2304 * k * h :=
      dvd_add hz (dvd_mul_of_dvd_right h11 _)
    rw [pow_succ]
    rw [show hit.eval (t + -48 * h) - c = (hit.eval t - c) *
        (1 - 48 * hit.derivative.eval t + 2304 * k * h) by rw [hk]; dsimp [h]; ring]
    exact mul_dvd_mul hj hcoef

/-- The selected positive representative has exact depth `e` at the sum mark. All other
listed factors are units at 11 and the first residues make `(r,1)` admissible. -/
theorem exact_depth_seed (e : ℕ) (he : 0 < e) :
    ∃ r : ℤ, 1 < r ∧ r < 6 * 11 ^ (e + 1) ∧ r % 6 = 1 ∧ r % 11 = 2 ∧
      11 ^ (e + 1) ∣ hit.eval r - 11 ^ e ∧
      11 ^ e ∣ hit.eval r ∧ ¬11 ^ (e + 1) ∣ hit.eval r ∧ ¬11 ∣ otherFactors.eval r := by
  let M : ℤ := 6 * 11 ^ (e + 1)
  obtain ⟨t, ht6, ht11, ht⟩ := lift_to_power (11 ^ e) (dvd_pow_self 11 he.ne') (e + 1)
  let r := t % M
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by dsimp [M]; positivity)
  have hrM : r < M := Int.emod_lt_of_pos _ (by dsimp [M]; positivity)
  have hdiff : M ∣ r - t := (Int.mod_modEq t M).symm.dvd
  have h6 : (6 : ℤ) ∣ M := dvd_mul_right _ _
  have hp : (11 : ℤ) ^ (e + 1) ∣ M := dvd_mul_left _ _
  have h6' := h6.trans hdiff
  have hp' := hp.trans hdiff
  have h11 := (dvd_pow_self (11 : ℤ) (Nat.succ_ne_zero e)).trans hp'
  have hres : r % 11 = 2 := by omega
  have hr : 11 ^ (e + 1) ∣ hit.eval r - 11 ^ e := by
    have hd := hp'.trans (sub_dvd_eval_sub r t hit)
    rw [show hit.eval r - 11 ^ e = (hit.eval r - hit.eval t) + (hit.eval t - 11 ^ e) by ring]
    exact dvd_add hd ht
  refine ⟨r, by omega, hrM, by omega, hres, hr, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hr
    refine ⟨11 * z + 1, ?_⟩
    rw [pow_succ] at hz
    linear_combination hz
  · intro hn
    have hbad : (11 : ℤ) ^ (e + 1) ∣ 11 ^ e := by
      have hz := dvd_sub hn hr
      rwa [show hit.eval r - (hit.eval r - 11 ^ e) = 11 ^ e by ring] at hz
    have hle := Int.le_of_dvd (show (0 : ℤ) < 11 ^ e by positivity) hbad
    rw [pow_succ] at hle
    linarith [show (0 : ℤ) < 11 ^ e by positivity]
  · intro ho
    have hd := (show 11 ∣ r - 2 by omega).trans (sub_dvd_eval_sub r 2 otherFactors)
    have hb : (11 : ℤ) ∣ otherFactors.eval 2 := by
      have hz := dvd_sub ho hd
      rwa [show otherFactors.eval r - (otherFactors.eval r - otherFactors.eval 2) =
          otherFactors.eval 2 by ring] at hz
    norm_num [otherFactors, numerator, denominator] at hb

#print axioms exact_depth_seed

end
end FirstLinearHensel
