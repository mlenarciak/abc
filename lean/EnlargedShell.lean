import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace EnlargedShell

/-- Two cutoffs for the selected-prime Taylor order. Exponents are
integers with a and n denoting x and additional y orders, respectively. -/
theorem local_gain (D q e h a n A : ℕ)
    (hD : D ≤ q*a+n) (hextra : A ≤ a → 2*D ≤ q*a+2*n)
    (he : q*h ≤ 2*e) :
    D*h ≤ e*a+h*n+A*(q*h-e) := by
  by_cases ha : A ≤ a
  · have h1 := Nat.mul_le_mul_right h (hextra ha)
    have h2 := Nat.mul_le_mul_right a he
    calc
      _ ≤ e*a+h*n := by nlinarith
      _ ≤ _ := Nat.le_add_right _ _
  · have h1 := Nat.mul_le_mul_right h hD
    have h2 := Nat.mul_le_mul_right (q*h-e) (Nat.le_of_lt (Nat.lt_of_not_ge ha))
    have h3 := Nat.mul_le_mul_right a (show q*h ≤ e+(q*h-e) by omega)
    nlinarith only [h1,h2,h3]

end EnlargedShell
