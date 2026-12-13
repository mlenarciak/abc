module

public import ShiftSigned
import ShiftSpecialize

@[expose] public section
noncomputable section

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational

theorem affine_unconditional (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 3073/1000)) :
    (1-4/3*ε) * (t.H-t.R) < (8/3*ε + 2 / P.s + 56 / P.W) * t.H :=
  affine_radical signedLine P t hp he he' hi

theorem general_unconditional (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε η : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 3073/1000))
    (hbudget : (8/3 + 4/3*η)*ε + 2/P.s + 56/P.W ≤ η) :
    (1-η)*t.H < t.R :=
  general signedLine P t hp he he' hi hbudget

theorem sixteenth_unconditional (P : Params) (t : Triple) (hp : P.H = t.H)
    (hw : P.W = P.s) (hs : 41 ≤ log P.s) :
    (15/16)*t.H < t.R :=
  sixteenth signedLine P t hp hw hs

#print axioms affine_unconditional
#print axioms general_unconditional
#print axioms sixteenth_unconditional

end ABCHeight.Shift
