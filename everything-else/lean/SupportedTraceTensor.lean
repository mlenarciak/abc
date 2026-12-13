import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
Seven simultaneous linear forms for the balanced range in the signed
alternating Pell word. The one-coordinate factor is written first so
the change of basis is lower triangular.
-/

namespace SupportedTraceTensor
open Matrix

variable {K : Type*} [CommRing K]

def lift (u H v W : K) : Fin 7 → K :=
  ![u, u*v^2, u*v*W, u*W^2, H*v^2, H*v*W, H*W^2]

def forms (α z : K) : Matrix (Fin 7) (Fin 7) K :=
  !![α, 0, 0, 0, 0, 0, 0;
     0, α^3, 0, 0, 0, 0, 0;
     0, α^3, -α^2, 0, 0, 0, 0;
     0, α^3, -2*α^2, α, 0, 0, 0;
     0, α^3, 0, 0, -α^2, 0, 0;
     -z*α, α^3, -α^2, 0, -α^2, α, 0;
     0, α^3, -2*α^2, α, -α^2, 2*α, -1]

theorem determinant (α z : K) : (forms α z).det = -(α^10) := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [Fin.prod_univ_succ, forms]
    ring
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)

theorem evaluate (α z u H v W : K) :
    let q := α*u
    let Q := α*v
    let r := q-H
    let t := Q-W
    forms α z *ᵥ lift u H v W =
      ![q, q*Q^2, q*Q*t, q*t^2, r*Q^2, r*Q*t-z*q, r*t^2] := by
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, forms, lift] <;> ring

/-- Here x = A/d, y = 1/(dA), B = b/(d² hⁿ), L = hᵏ, and R is
the remaining error in the expansion for t. -/
theorem balanced_cancellation (q r t a x y B L R : K)
    (hr : L*r = a*x+t) (ht : t = y+B+R) :
    r*(L*q)*t-a*x*y*q = q*(a*x*B+a*x*R+t^2) := by
  linear_combination q*t*hr + q*a*x*ht

/-- Total multiplicity of the supported factor in the seven coordinates. -/
theorem finite_product (u H W L : K) :
    (∏ i : Fin 7, lift u H (L*u) W i) = u^10 * H^3 * L^6 * W^6 := by
  simp [Fin.prod_univ_succ, lift]
  ring

/-- The order on the seven limiting log weights is strict and their
sum is one unit below the saving from the supported factor. -/
theorem exponent_gap (k : ℤ) (hk : 2 ≤ k) :
    let w := 2*k^2+k
    ((-2*k < w-2*k) ∧ (w-2*k < w-1) ∧ (w-1 < w) ∧ (w < 2*w) ∧
      (2*w < 2*w+2*k) ∧ (2*w+2*k < 3*w+2*k)) ∧
      w + (3*w+2*k) + 2*w + (w-2*k) + (2*w+2*k) + (w-1) + (-2*k) = 10*w-1 := by
  dsimp only
  constructor
  · repeat' first | constructor | nlinarith
  · ring

end SupportedTraceTensor

#print axioms SupportedTraceTensor.determinant
#print axioms SupportedTraceTensor.evaluate
#print axioms SupportedTraceTensor.balanced_cancellation
#print axioms SupportedTraceTensor.finite_product
#print axioms SupportedTraceTensor.exponent_gap
