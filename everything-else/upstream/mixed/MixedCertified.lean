import MixedUniform
import MixedExamples
import MixedResolve

/-! The shared-cap transfer with its triangular premise discharged. -/
namespace ABCHeight.Certified

open ABCHeight.Shift ABCHeight.Joint
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

theorem improved_mixed {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ))
    (hw : 100 ≤ w) (hws : w ≤ (s:ℝ)) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.mixedCost s w ≤ log c) :
    (1-1280/1000/(log s+27868/10000))*(log c-log (radical (a*b*c))) <
    (1280/500/(log s+27868/10000)+58/w)*log c :=
  Joint.improved_mixed Mixed.shared_input hs hw hws ha hb hadd cop hH

theorem every_mixed_defect (η : ℝ) (hη : 0 < η)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower (mixedIndex η):ℝ) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) :=
  Joint.every_mixed_defect Mixed.shared_input η hη ha hb hadd cop hH

theorem mixed_11 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 22:ℝ) ≤ log c) :
    10/11*log c < log (radical (a*b*c)) :=
  Joint.mixed_11 Mixed.shared_input ha hb hadd cop hH

theorem mixed_16 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 30:ℝ) ≤ log c) :
    15/16*log c < log (radical (a*b*c)) :=
  Joint.mixed_16 Mixed.shared_input ha hb hadd cop hH

theorem mixed_64 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 112:ℝ) ≤ log c) :
    63/64*log c < log (radical (a*b*c)) :=
  Joint.mixed_64 Mixed.shared_input ha hb hadd cop hH

theorem mixed_128 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 221:ℝ) ≤ log c) :
    127/128*log c < log (radical (a*b*c)) :=
  Joint.mixed_128 Mixed.shared_input ha hb hadd cop hH

theorem quartic_221_odd {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s) (ho : Odd r) (hp : Odd s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 221:ℝ) :=
  Joint.quartic_221_odd Mixed.shared_input hs hr cop ho hp hex

theorem quartic_221 {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 221:ℝ) :=
  Joint.quartic_221 Mixed.shared_input hrs hex

#print axioms improved_mixed
#print axioms every_mixed_defect
#print axioms mixed_11
#print axioms mixed_16
#print axioms mixed_64
#print axioms mixed_128
#print axioms quartic_221_odd
#print axioms quartic_221
end ABCHeight.Certified
