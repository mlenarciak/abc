import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace FirstMirrorDigit

open Polynomial

private abbrev R := ZMod 24389

/-- Two evaluations determine the value throughout the disk 29 + 29²z modulo 29³. -/
theorem polynomial_shift (F : Polynomial (ZMod 24389)) (z : ZMod 24389) :
    F.eval (29 + 841 * z) = F.eval 29 + 29 * z * (F.eval 29 - F.eval 0) := by
  have hc : (29 : R) ^ 3 = 0 := by decide
  have hs : (29 + 841 * z) ^ 2 = (29 : R) ^ 2 := by
    linear_combination (2 * z + 29 * z ^ 2) * hc
  have ht : (29 + 841 * z) ^ 3 = 0 := by
    rw [show 29 + 841 * z = 29 * (1 + 29 * z) by ring, mul_pow, hc, zero_mul]
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    simp only [eval_add, hF, hG]
    ring
  | monomial n a =>
    simp only [eval_monomial]
    match n with
    | 0 => simp
    | 1 => simp; ring
    | 2 =>
      rw [hs]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
      linear_combination -(z * a) * hc
    | n + 3 =>
      rw [pow_add, ht, mul_zero, pow_add, hc, mul_zero]
      simp

/-- The specified endpoint values give an affine normalized digit. -/
theorem evaluated_shift (F : Polynomial (ZMod 24389)) (z : ZMod 24389)
    (h₀ : F.eval 0 = -19546) (h₂₉ : F.eval 29 = 7569) :
    F.eval (29 + 841 * z) = 841 * (9 + 7 * z) := by
  rw [polynomial_shift, h₀, h₂₉]
  have h : (29 : R) * (7569 - -19546) = 841 * 7 := by decide
  linear_combination z * h

/-- Vanishing modulo 29³ detects the residue of an integer representative modulo 29. -/
theorem vanishing_iff_digit (F : Polynomial (ZMod 24389)) (z : ℤ)
    (h₀ : F.eval 0 = -19546) (h₂₉ : F.eval 29 = 7569) :
    F.eval (29 + 841 * (z : ZMod 24389)) = 0 ↔ (z : ZMod 29) = 7 := by
  rw [evaluated_shift F _ h₀ h₂₉]
  have hL := ZMod.intCast_zmod_eq_zero_iff_dvd (841 * (9 + 7 * z)) 24389
  have hR := ZMod.intCast_zmod_eq_zero_iff_dvd (z - 7) 29
  push_cast at hL hR
  rw [hL, ← sub_eq_zero, hR]
  omega

/-- For a canonical digit the residue condition gives equality in the integers. -/
theorem unique_digit (F : Polynomial (ZMod 24389)) (z : ℤ)
    (hz₀ : 0 ≤ z) (hz₂₉ : z < 29)
    (h₀ : F.eval 0 = -19546) (h₂₉ : F.eval 29 = 7569)
    (h : F.eval (29 + 841 * (z : ZMod 24389)) = 0) : z = 7 := by
  have hd := (vanishing_iff_digit F z h₀ h₂₉).mp h
  have hR := ZMod.intCast_zmod_eq_zero_iff_dvd (z - 7) 29
  push_cast at hR
  have hdiv := hR.mp (sub_eq_zero.mpr hd)
  omega

end FirstMirrorDigit

#print axioms FirstMirrorDigit.polynomial_shift
#print axioms FirstMirrorDigit.evaluated_shift
#print axioms FirstMirrorDigit.vanishing_iff_digit
#print axioms FirstMirrorDigit.unique_digit
