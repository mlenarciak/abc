import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace GaussianPellOrientations

def realSq (u v a b : ℤ) := u * (a^2 - b^2) - 2*v*a*b
def imagSq (u v a b : ℤ) := v * (a^2 - b^2) + 2*u*a*b
def bx (u v r s : ℤ) := u*r-v*s
def byy (u v r s : ℤ) := -(u*s+v*r)

theorem det_basis (u v r s : ℤ) (hi : imagSq u v r s = 1) :
    r * byy u v r s - s * bx u v r s = -1 := by
  unfold imagSq at hi
  unfold byy bx
  linear_combination -hi

theorem inverse_basis (r s c d a b : ℤ) (h : r*d-s*c = -1) :
    r*(c*b-d*a)+c*(s*a-r*b)=a ∧
    s*(c*b-d*a)+d*(s*a-r*b)=b := by
  constructor
  · linear_combination -a*h
  · linear_combination -b*h

theorem imag_transform (u v r s X Y : ℤ) (hi : imagSq u v r s = 1) :
    imagSq u v (r*X+bx u v r s*Y) (s*X+byy u v r s*Y) =
    X^2-(u^2+v^2)*Y^2 := by
  unfold imagSq at *
  unfold bx byy
  linear_combination (X^2-(u^2+v^2)*Y^2)*hi

theorem real_transform (u v r s X Y : ℤ) :
    realSq u v (r*X+bx u v r s*Y) (s*X+byy u v r s*Y) =
    realSq u v r s*(X^2+(u^2+v^2)*Y^2) +
      2*(u^2+v^2)*(r^2+s^2)*X*Y := by
  unfold realSq bx byy
  ring

theorem norm_transform (u v r s X Y : ℤ) :
    (r*X+bx u v r s*Y)^2 + (s*X+byy u v r s*Y)^2 =
    (r^2+s^2)*(X^2+(u^2+v^2)*Y^2)+2*realSq u v r s*X*Y := by
  unfold bx byy realSq
  ring

/-- The coefficient of √m in (U+p√m)(X+Y√m)² at (X,Y)=(U,p). -/
theorem next_coefficient (m U p : ℤ) (h : U^2-m*p^2 = -1) :
    p*(U^2+m*p^2)+2*U*U*p = p*(4*U^2+1) := by
  linear_combination -p*h

end GaussianPellOrientations
