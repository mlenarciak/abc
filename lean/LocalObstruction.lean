import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CongruenceReview

theorem twoDivision (x b : ZMod 3) (hb : b = 0) :
    4*x^3 - 4*x + 4*b + 1 ≠ 0 := by
  subst b
  fin_cases x <;> decide

theorem threeDivision (x b : ZMod 5) (hb : b = 0) :
    3*x^4 - 6*x^2 + 3*(4*b+1)*x - 1 ≠ 0 := by
  subst b
  fin_cases x <;> decide

end CongruenceReview

#print axioms CongruenceReview.twoDivision
#print axioms CongruenceReview.threeDivision
