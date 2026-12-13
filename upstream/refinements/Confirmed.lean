module

public import WideSigned
import SignedSpecialize

@[expose] public section
noncomputable section

namespace ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational

theorem general_unconditional (P : Params) (t : Triple) (hp : P.H = t.H)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 8) (hi : 1 ≤ ε * (log P.s + 321/125)) :
    (1 - (327/100 * ε + 2 / P.s + 40 / (P.s:ℝ))) * t.H < t.R :=
  wide_general signedLine P t hp he he' hi

theorem smooth_sixteenth_unconditional (P : Params) (t : Triple) (hp : P.H = t.H)
    (ha : t.a = 1) (hb : log (radical t.b) ≤ 100) (hs : 167/5 ≤ log P.s) :
    (15/16) * t.H < t.R :=
  smooth_sixteenth signedLine P t hp ha hb hs

#print axioms general_unconditional
#print axioms smooth_sixteenth_unconditional

end ABCHeight.Sharp
