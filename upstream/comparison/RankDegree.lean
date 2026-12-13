module

/- At the leg cost in the revised schedule, compare a central shift with
   the height available for polynomial evaluation. The logarithm of the
   mask bound is X, and z is the log of the maximum of one and the shift. -/

public import RankBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace ABCHeight.Displacement

open Real

variable {s q δ h H E z X K L : ℝ}

/-- The elementary consequence of the Taylor estimate for a central shift.
The first alternative is the case where the shift is at most twice the mask
bound. The second uses the output scale half the absolute value of the shift. -/
public theorem translation_bound (hs : 2 ≤ s) (hq : 1 ≤ q)
    (hh : 0 ≤ H) (hd : 0 ≤ δ) (hd' : δ ≤ 1/4)
    (cost : h = q*H/(96000*s^2))
    (leg : z ≤ X+1 ∨ z-X-1 ≤ 4+32*δ*(h+2)/(3*(3*s*q))) :
    z ≤ X+13+δ*H/(27000*s^3) := by
  have sp : 0 < s := by linarith
  have qp : 0 < q := by linarith
  have hs' : 1 ≤ s*q := by nlinarith
  have ht : 64*δ/(9*s*q) ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hd',hs']
  have he : 32*δ*(h+2)/(3*(3*s*q)) = δ*H/(27000*s^3)+64*δ/(9*s*q) := by
    rw [cost]
    field_simp
    ring
  rcases leg with h₀ | h₀
  · linarith only [h₀, show 0 ≤ δ*H/(27000*s^3) by positivity]
  · linarith only [h₀, he, ht]

/-- If the log-height of a target is recovered at small coefficient and
mask cost, total degree has to pay for the reciprocal rank tolerance. -/
public theorem degree_floor (hs : 2 ≤ s) (hH : 0 < H) (hK : 0 ≤ K) (hX : 13 ≤ X)
    (hL : L ≤ H/4) (mask : 8*K*X ≤ H)
    (axes : z ≤ X+13+exp (-E)*H/(27000*s^3))
    (eval : H ≤ L+K*z) :
    13500*s^3*exp E ≤ K := by
  have sp : 0 < s := by linarith
  have fee := mul_le_mul_of_nonneg_left axes hK
  have aux : H/2 ≤ K*(exp (-E)*H/(27000*s^3)) := by
    linarith only [hL,mask,eval,fee,mul_le_mul_of_nonneg_left hX hK]
  rw [exp_neg,← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)] at aux
  have final := mul_le_mul_of_nonneg_right aux (exp_pos E).le
  field_simp at final
  linarith only [final]

#print axioms translation_bound
#print axioms degree_floor

end ABCHeight.Displacement
