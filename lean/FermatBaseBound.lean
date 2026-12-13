import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Arithmetic used in the generalized Fermat base bound.

This file verifies the passage from two lcm estimates to a common
divisor, the mean simplex degree and the strict rational margins of the
determinant comparison.
The estimates themselves and Fermat's Last Theorem are not assumed as
Lean axioms or proved here.
-/

namespace FermatBaseBound

/-- Two least common multiples sharing a positive argument. -/
theorem product_le (A B C : ℕ) (hA : 0 < A) :
    A * B * C ≤ Nat.gcd A (Nat.gcd B C) * Nat.lcm A B * Nat.lcm A C := by
  have hh : Nat.gcd (Nat.gcd A B) (Nat.gcd A C) = Nat.gcd A (Nat.gcd B C) := by
    rw [Nat.gcd_assoc, Nat.gcd_left_comm B A C, ← Nat.gcd_assoc, Nat.gcd_self]
  have h₁ : Nat.lcm (Nat.gcd A B) (Nat.gcd A C) ≤ A :=
    Nat.le_of_dvd hA (Nat.lcm_dvd (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_left A C))
  have h₂ : Nat.gcd A B * Nat.gcd A C ≤ Nat.gcd A (Nat.gcd B C) * A := by
    rw [← Nat.gcd_mul_lcm (Nat.gcd A B) (Nat.gcd A C), hh]
    exact Nat.mul_le_mul_left _ h₁
  apply Nat.le_of_mul_le_mul_left _ hA
  calc
    _ = (A * B) * (A * C) := by ring
    _ = (Nat.gcd A B * Nat.gcd A C) * Nat.lcm A B * Nat.lcm A C := by
      rw [← Nat.gcd_mul_lcm A B, ← Nat.gcd_mul_lcm A C]
      ring
    _ ≤ (Nat.gcd A (Nat.gcd B C) * A) * Nat.lcm A B * Nat.lcm A C :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)
    _ = _ := by ring

/-- The arithmetic contradiction requires a strict inequality. -/
theorem common_divisor (A B C : ℕ) (hA : 0 < A)
    (h : 2 * Nat.lcm A B * Nat.lcm A C < A * B * C) :
    2 < Nat.gcd A (Nat.gcd B C) := by
  by_contra! hle
  exact Nat.not_lt_of_ge ((product_le A B C hA).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle))) h

/-- First moment over the simplex of total degree at most s, with d+1 variables. -/
theorem degree_moment (d s : ℕ) :
    ∑ i ∈ Finset.range (s+1), i * (i+d).choose d =
      (d+1) * (s+d+1).choose (d+2) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_add, Nat.choose_succ_succ (s+d+1) (d+1)]
    rw [Nat.mul_add, Nat.add_comm ((d+1) * _), Nat.add_left_inj]
    rw [Nat.mul_comm (d+1), Nat.choose_succ_right_eq, Nat.mul_comm]
    congr 1
    omega

/-- After clearing the common denominator d+2, the mean total degree is
(d+1)s/(d+2). The number of variables is d+1. -/
theorem mean_degree (d s : ℕ) :
    (d+2) * (∑ i ∈ Finset.range (s+1), i * (i+d).choose d) =
      (d+1) * s * (∑ i ∈ Finset.range (s+1), (i+d).choose d) := by
  rw [degree_moment, Nat.sum_range_add_choose, Nat.mul_comm (d+2),
    Nat.mul_assoc, Nat.choose_succ_right_eq, Nat.mul_assoc]
  rw [show s + d + 1 - (d+1) = s by omega, Nat.mul_comm _ s]

def t₀ : ℚ := (32/1000 - 1/170) / (2001/1000)
def b : ℚ := 968/1000
def ω : ℚ := 1 - 100/101 * b
def Z₀ : ℚ := 170 * (2001/1000) * (1-t₀)^101 / (101 * b^100)

set_option maxHeartbeats 800000 in
/-- Compression, grid spacing, prime search and the two final bounds. -/
theorem margins :
    (2001/1000 : ℚ) / 100 + 2/170 < 32/1000 ∧
    (1/2000 : ℚ) < 1/1000 * (85/100) ∧
    (3/100 : ℚ) * (1-1/100) < 4/100 ∧
    (1/100 : ℚ) < 3/100 * (1-1/100) ∧
    814/100000 < 85/100 * (ω - 32/1000) ∧
    1/100 * (ω + Z₀ * (t₀ + 2 * (1-t₀) / 102)) < 791/100000 := by
  norm_num [ω, Z₀, t₀, b]

end FermatBaseBound

#print axioms FermatBaseBound.common_divisor
#print axioms FermatBaseBound.mean_degree
#print axioms FermatBaseBound.margins
