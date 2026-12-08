import TraceTwo
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace ABCFanout.TraceTwo
open WeierstrassCurve.Affine

def congruentOne (K : Type*) [Field K] : WeierstrassCurve.Affine K := ⟨0,0,0,-1,0⟩

def abscissa {K : Type*} [Field K] {W : WeierstrassCurve.Affine K} : W.Point → Option K
  | .zero => none
  | .some x _ _ => some x

theorem double_point {K : Type*} [Field K] [CharZero K] [DecidableEq K] {x y : K}
    (R : (congruentOne K).Nonsingular x y) (hy : y≠0) :
    abscissa (2 • (Point.some x y R)) = some ((x^2+1)^2/(4*x*(x^2-1))) := by
  let W := congruentOne K
  have negy : y≠W.negY x y := by
    change y≠ -y-0*x-0
    intro eq
    apply hy
    linear_combination (norm := ring) eq/2
  rw [two_nsmul,Point.add_self_of_Y_ne negy]
  change some (W.addX x x (W.slope x x y y))=_
  rw [slope_of_Y_ne rfl negy]
  apply congrArg some
  have h := (equation_iff _ _).mp R.1
  have ec : y^2=x^3-x := by simpa [congruentOne,sub_eq_add_neg] using h
  convert duplicate ec hy using 1
  dsimp [W,congruentOne,addX,negY]
  ring_nf

#print axioms double_point
end ABCFanout.TraceTwo
