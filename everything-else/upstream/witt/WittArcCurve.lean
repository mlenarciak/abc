import WittArcClear
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # The polynomial curve lifting the opposite projective direction -/

noncomputable section

namespace ABCHeight.WittArc

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}

theorem arc_cleared [CommRing k] [CharP k p] (h : ℕ) (b : k) (R : WittVector p k) :
    truncate (h+1) (L h b (b^(h+1)) R *
        (teichmuller p (b * arcA b R ^ h) - verschiebung (arcY h b R))) =
      truncate (h+1) (teichmuller p (b^h * arcA b R) * teichmuller p (b * arcA b R ^ h)) := by
  let T := truncate (p := p) (R := k) (h+1)
  have he : T (arcN h b R * arcD b R) = T (teichmuller p (arcA b R) ^ (h+1)) := by
    rw [arcN_mul_arcD, map_add, map_mul, show T (arcE b R ^ (h+1)) = 0 from
          truncate_pow_zero h _ (arcE_coeff_zero _ _), zero_mul, add_zero]
  have hL : T (L h b (b^(h+1)) R * (teichmuller p b - p)) =
      T (teichmuller p (b^(h+1)) * arcD b R) := by
    rw [L_telescoping, map_sub, show T ((p : WittVector p k) ^ (h+1)) = 0 from
          truncate_ppow h, sub_zero]
    rfl
  rw [arcY, V_drop _ (arcDiff_coeff_zero _ _ _), arcDiff, sub_sub_cancel]
  change T _ = T _
  calc
    _ = T ((L h b (b^(h+1)) R * (teichmuller p b - p)) * arcN h b R) := by
      rw [mul_comm (arcN h b R), mul_assoc]
    _ = T ((teichmuller p (b^(h+1)) * arcD b R) * arcN h b R) := by
      rw [map_mul, hL, ← map_mul]
    _ = T (teichmuller p (b^(h+1)) * teichmuller p (arcA b R) ^ (h+1)) := by
      rw [mul_assoc, mul_comm (arcD b R), map_mul T, he, ← map_mul]
    _ = _ := by
      rw [← map_pow, ← map_mul, ← map_mul]
      congr 2
      ring

variable [Field k] [CharP k p]

theorem arc_cancel (h : ℕ) (g a : k) (U Y : WittVector p k) (hg : g ≠ 0)
    (hc : truncate (h+1) (U * (teichmuller p g - verschiebung Y)) =
      truncate (h+1) (teichmuller p a * teichmuller p g)) :
    truncate (h+1) U =
      truncate (h+1) (teichmuller p a * B (teichmuller p ((g^p)⁻¹) * Y)) := by
  let W := teichmuller p ((g^p)⁻¹) * Y
  have hv : teichmuller p g * verschiebung W = verschiebung Y := by
    rw [teich_mul_V, show W = teichmuller p ((g^p)⁻¹) * Y from rfl, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hg), map_one, one_mul]
  have hi : teichmuller p g * teichmuller p g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hg, map_one]
  have hi' : (teichmuller p g - verschiebung Y) * (teichmuller p g⁻¹ * B W) = 1 := by
    rw [← hv]
    calc
      _ = (teichmuller p g * teichmuller p g⁻¹) * ((1 - verschiebung W) * B W) := by
        ring
      _ = 1 := by rw [hi, mul_B, one_mul]
  have eq := congrArg (fun Z : TruncatedWittVector p (h+1) k =>
      Z * truncate (h+1) (teichmuller p g⁻¹ * B W)) hc
  change truncate _ _ * truncate _ _ = truncate _ _ * truncate _ _ at eq
  rw [← map_mul, ← map_mul, mul_assoc U, hi', mul_one, mul_assoc (teichmuller p a),
      ← mul_assoc (teichmuller p g), hi, one_mul] at eq
  exact eq

theorem arc_at (h : ℕ) (b : k) (R : WittVector p k) (hb : b ≠ 0)
    (hg : arcA b R ^ h ≠ 0) (j : ℕ) (hj : j ≤ h) :
    (L h b (b^(h+1)) R).coeff j =
      (teichmuller p (b^h * arcA b R) *
       B (teichmuller p (((b * arcA b R ^ h)^p)⁻¹) * arcY h b R)).coeff j := by
  let i : Fin (h+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact congrArg (fun Z : TruncatedWittVector p (h+1) k => Z.coeff i)
    (arc_cancel h _ _ _ _ (mul_ne_zero hb hg) (arc_cleared h b R))


open Polynomial

/-- A projective family with polynomial coefficients and the prescribed special fiber. -/
theorem curve (h : ℕ) (R : WittVector p k) :
    ∃ (a g : Polynomial k) (Y : WittVector p (Polynomial k)),
      a.eval 0 = 1 ∧ g.eval 0 = 1 ∧
      WittVector.map (evalRingHom 0) Y = WittVector.frobenius (B (WittVector.frobenius R)) ∧
      ∀ b : k, b ≠ 0 → g.eval b ≠ 0 → a.eval b ≠ 0 →
        ∀ j ≤ h, (L h b (b^(h+1)) R).coeff j =
          (teichmuller p (b^h * a.eval b) *
            B (teichmuller p (((b * g.eval b)^p)⁻¹) *
              WittVector.map (evalRingHom b) Y)).coeff j := by
  let R' := WittVector.map (C : k →+* Polynomial k) R
  let a := arcA X R'
  let Y := arcY h X R'
  have ha (b : k) : a.eval b = arcA b R := by
    simp only [a, arcA, R', map_coeff, eval_add, eval_one, eval_mul, eval_X, eval_C]
  have hY (b : k) : WittVector.map (evalRingHom b) Y = arcY h b R := by
    have hr : WittVector.map (evalRingHom b) R' = R := by
      ext j
      rw [map_coeff, show R' = WittVector.map (C : k →+* Polynomial k) R from rfl, map_coeff]
      exact eval_C
    rw [show Y = arcY h X R' from rfl, arcY_map, hr]
    exact congrArg (fun c => arcY h c R) eval_X
  refine ⟨a, a^h, Y, ?_, ?_, ?_, ?_⟩
  · rw [ha, arcA_zero]
  · rw [eval_pow, ha, arcA_zero, one_pow]
  · rw [hY, arcY_zero]
  · intro b hb hg _ j hj
    rw [eval_pow, ha] at hg
    rw [eval_pow, ha, hY]
    exact arc_at h b R hb hg j hj

end ABCHeight.WittArc
