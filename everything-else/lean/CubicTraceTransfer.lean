import Mathlib.Tactic

/-!
# Polynomial identities for the cubic trace transfer

These identities are valid over any commutative ring. Multiplying by the
derivative avoids cancellation and division, even at singular specializations.
Field discriminants, integral lattices and conductor estimates enter separately.
-/

namespace CubicTraceTransfer

variable {R : Type*} [CommRing R]

/-- The discriminant of a monic cubic in its roots. -/
def disc (a b c : R) : R := ((a - b) * (b - c) * (c - a)) ^ 2

/-- The value of the discriminant divided by the derivative at the first root,
written as a polynomial. -/
def weight (a b c : R) : R := (a - b) * (b - c) * (c - a) * (c - b)

theorem weight_derivative (a b c : R) :
    weight a b c * ((a - b) * (a - c)) = disc a b c := by
  unfold weight disc
  ring

theorem weight_square (a b c : R) :
    (weight a b c) ^ 2 = disc a b c * (b - c) ^ 2 := by
  unfold weight disc
  ring

theorem weight_sum (a b c : R) :
    weight a b c + weight b c a + weight c a b = 0 := by
  unfold weight
  ring

theorem weight_norm (a b c : R) :
    weight a b c * weight b c a * weight c a b = -(disc a b c ^ 2) := by
  unfold weight disc
  ring

/-- For a short cubic with roots summing to zero, recover the Mordell
parameter from its discriminant, including the factor 108. -/
theorem mordell {a b c x y : R} (h : a + b + c = 0)
    (hx : a*b + b*c + c*a = -3*x) (hy : a*b*c = 2*y) :
    disc a b c = -108 * (y^2 - x^3) := by
  have hc : c = -(a + b) := by linear_combination h
  have hp : disc a b c = -4 * (a*b + b*c + c*a)^3 - 27 * (a*b*c)^2 := by
    rw [hc]
    unfold disc
    ring
  rw [hp, hx, hy]
  ring

/-- The cubic for the nonidentity 2-torsion in the general Weierstrass
invariants. This polynomial identity is taken before minimal scaling. -/
theorem two_torsion (t b₂ b₄ b₆ : R) :
    (12*t + b₂)^3 - 3*(b₂^2 - 24*b₄)*(12*t + b₂)
      - 2*(-b₂^3 + 36*b₂*b₄ - 216*b₆)
      = 432*(4*t^3 + b₂*t^2 + 2*b₄*t + b₆) := by
  ring

theorem double_root (t r : R) :
    t^3 - 3*r^2*t - 2*r^3 = (t + r)^2 * (t - 2*r) := by
  ring

/-- Binary cubic trace element at the first root, with leading coefficient A. -/
def value (A x y a b c : R) : R := A^3 * (x - a*y) * weight a b c

theorem binary_norm (A x y a b c : R) :
    value A x y a b c * value A x y b c a * value A x y c a b =
    -(A^4 * disc a b c)^2 * (A * (x-a*y) * (x-b*y) * (x-c*y)) := by
  unfold value
  rw [show -(A^4 * disc a b c)^2 = A^8 * -(disc a b c ^ 2) by ring,
      ← weight_norm]
  ring

/-- Pair the element with all three basis vectors of the cubic order. -/
theorem binary_dual (A x y a b c : R) :
    let va := value A x y a b c
    let vb := value A x y b c a
    let vc := value A x y c a b
    let B := -A * (a + b + c)
    let Δ := A^4 * disc a b c
    va + vb + vc = 0 ∧
    va * (A*a) + vb * (A*b) + vc * (A*c) = -Δ*y ∧
    va * (A*a^2 + B*a) + vb * (A*b^2 + B*b) + vc * (A*c^2 + B*c) = Δ*x := by
  dsimp only [value, weight, disc]
  constructor
  · ring
  constructor <;> ring

end CubicTraceTransfer
