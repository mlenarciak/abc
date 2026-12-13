module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import ShiftTarget
public import ShiftLine
import DigitTransport.Bounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import DigitTransport.OneTarget

/-!
Applying the transfer to a line with a signed loss.  With degree padding the constants are
displayed before any asymptotic simplification.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational

namespace Setup

theorem wide_signed_build (line : SignedLine) (C : Setup)
    (hi : 1 ≤ C.ε * (log C.s + 3073/1000)) (bad : C.wideDeficit) :
    Nonempty (Example C.toParams ℚ) := by
  let θ := C.ε / 2
  have he : 0 < θ := half_pos C.pos
  have he' : θ ≤ 1 / 16 := by unfold θ; linarith only [C.small]
  have hl : 1 / 2 ≤ θ * (log C.s + 3073/1000) := by unfold θ; linarith only [hi]
  have hs : 10000 ≤ C.s := by
    exact_mod_cast ((by norm_num : (10000 : ℝ) ≤ 10^10).trans C.s_lo)
  have ht : C.s ^ 3 + 2 ≤ C.T :=
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)) _).trans
      C.length_bound_le_degree
  have hn : Witness C.s C.T (1-8/3*θ) 6 := line he he' hl hs ht
  rw [show 1-8/3*θ = C.rate by unfold θ rate; ring] at hn
  exact C.wideBuild hn bad

end Setup

/-- Charge the main loss only to the repeated part of each entry. -/
theorem affine_radical (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 3073/1000)) :
    (1-4/3*ε) * (t.H-t.R) < (8/3*ε + 2 / P.s + 56 / P.W) * t.H := by
  let C : Setup := ⟨P, t, ε, he, he', hp⟩
  by_contra! h
  have bad : C.wideDeficit := by
    change (8/3*ε + 2/P.s + 56 * (1 / P.W)) * t.H ≤ _
    rw [mul_one_div]
    exact h
  obtain ⟨e⟩ := C.wide_signed_build line hi bad
  exact one_target _ _ e

theorem general (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε η : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 3073/1000))
    (hbudget : (8/3 + 4/3*η)*ε + 2/P.s + 56/P.W ≤ η) :
    (1-η)*t.H < t.R := by
  have hw := affine_radical line P t hp he he' hi
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-4/3*ε by linarith only [he'])
  linarith only [hw, mul_le_mul_of_nonneg_right hbudget t.H_pos.le]

theorem sixteenth (line : SignedLine) (P : Params) (t : Triple) (hp : P.H = t.H)
    (hw : P.W = P.s) (hs : 41 ≤ log P.s) :
    (15/16)*t.H < t.R := by
  rw [show (15/16:ℝ) = 1 - 1/16 by norm_num]
  apply general line P t hp (ε := 20/881) (by norm_num) (by norm_num) (by linarith only [hs])
  rw [hw]
  have hs2 : (10:ℝ)^10 ≤ (P.s:ℝ) := P.s_lo
  exact le_trans (add_le_add (add_le_add (le_refl _)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) P.s_lo))
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs2)) (by norm_num)

#print axioms affine_radical
#print axioms general
#print axioms sixteenth

end ABCHeight.Shift
