module

public import QuadBuild
import all QuadGain
public import ChannelCost
import DigitTransport.OneTarget
import Mathlib.Tactic.LinearCombination

/-!
The asymmetric radical bound with the certificate assumption isolated.
All numeric conditions are imposed before instantiating the rational data.
-/

@[expose] public section
noncomputable section

namespace ABCHeight.Quad

/-- The order-dependent loss in the square layer. Only used at x ≥ 32. -/
def ratio (x : ℝ) : ℝ := x / Real.log x

lemma ratio_pos {m : ℕ} (hm : 10^16 ≤ m) : 0 < ratio (order m) :=
  div_pos (by linarith only [order_lo hm]) (order_log_pos hm)

variable [WeakSide]

open ABCHeight.Sharp
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes

variable {m : ℕ}

theorem at_height (cert : CertInput) (t : Triple) (hm : 10^16 ≤ m)
    (hH : exp (exp (145*10^30*(m:ℝ)^54)) ≤ t.H) :
    (if weak=0 then recovery (1/(m:ℝ))/2*(t.H-log t.a) else 0) +
      (log (t.val weak)-log (radical (t.val weak)))/(13*ratio (order m)) +
      second (t.val weak)/32 <
      1/2*log (radical (other t weak)) + 12*t.H/(m:ℝ) := by
  have hm' : (10:ℝ)^16 ≤ m := by exact_mod_cast hm
  have hs : (10:ℝ)^10 ≤ m := by linarith
  obtain ⟨P,hp,hs'⟩ := Digits.realize hs ((Digits.cost_upper hs).trans hH)
  have hx : 0 < (m:ℝ) := by linarith
  have he : 0 < 1/(m:ℝ) := by positivity
  have hw : 2*(1/(m:ℝ)) ≤ 1/2 := by rw [← mul_div_assoc,div_le_iff₀ hx];linarith
  let C : Setup := ⟨P,t,1/(m:ℝ),he,by linarith only [hw,he],hp⟩
  have hτ : C.ε = 1/(C.s:ℝ) := by change 1/(m:ℝ)=1/(P.s:ℝ); rw [hs']
  by_contra! h
  have bad : deficit C := by
    unfold deficit Setup.τ
    change log (radical (other t weak)) + (9*(1/(m:ℝ)) + 15*(1/(P.s:ℝ)))*t.H ≤
      (if weak=0 then recovery (1/(m:ℝ))*(t.H-log t.a) else 0) +
        (log (t.val weak)-log (radical (t.val weak)))/(divisor (1/m)) + second (t.val weak)/16
    rw [hs',divisor_eq hm]
    unfold ratio at h
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
    convert h' using 1 <;> first | ring1 | split <;> ring
  obtain ⟨e⟩ := build cert C (hs'.symm ▸ hm) hτ hw (le_of_eq hτ.symm) bad
  exact one_target _ _ e

end ABCHeight.Quad
