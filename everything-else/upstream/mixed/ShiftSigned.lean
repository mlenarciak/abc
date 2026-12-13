module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import ShiftTarget
public import ShiftLine
import DigitTransport.Bounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain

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
end ABCHeight.Shift
