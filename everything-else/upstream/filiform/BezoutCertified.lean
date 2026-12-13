module
public import JointABC
public import BezoutCost
public import MixedResolve

public section

/-! The transfer with multiplicative correction and the shared triangular estimate. -/
namespace ABCHeight.Certified

open ABCHeight.Shift ABCHeight.Joint
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real Digits

theorem improved_bezout_exact {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ))
    (hw : 100 ≤ w) (hws : w ≤ (s:ℝ)) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.bezoutCost s w ≤ log c) :
    (1-1280/1000/(log s+27868/10000))*(log c-log (radical (a*b*c))) <
    (1280/500/(log s+27868/10000)+2/s+56/min (115*w) s)*log c :=
  Joint.improved_bezout_exact Mixed.shared_input hs hw hws ha hb hadd cop hH

theorem improved_bezout {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ))
    (hw : 100 ≤ w) (hws : w ≤ (s:ℝ)) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.bezoutCost s w ≤ log c) :
    (1-1280/1000/(log s+27868/10000))*(log c-log (radical (a*b*c))) <
    (1280/500/(log s+27868/10000)+58/min (115*w) s)*log c :=
  Joint.improved_bezout Mixed.shared_input hs hw hws ha hb hadd cop hH

#print axioms improved_bezout_exact
#print axioms improved_bezout
end ABCHeight.Certified
