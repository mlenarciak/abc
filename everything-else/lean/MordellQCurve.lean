import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Unramified-at-p Mordell Q-curve over Q(sqrt D)

For integers `c, W, D, Y` satisfying `c^2 * W^6 + 1 = D * Y^2` (such as the
benchmark family `(13 * 29^b)^2 + 1 = D * Y^2` with `b = 3m + r`, `c = 13 * 29^r`,
`W = 29^m`), the elliptic curve over `K = Q(sqrt D)` (with `s^2 = D`) defined by

    E_1 : y^2 = x^3 - 3 * c^2 * W^2 * x + 2 * c^2 * Y * s

has constant discriminant `Δ(E_1) = -1728 * c^4` (completely independent of `D`,
`Y`, `W`, and any moving prime `p ∣ Y`), integral `j`-invariant
`j(E_1) = -1728 * (c * W^3)^2`, and is a Q-curve isomorphic over `K(i)` to its
Galois conjugate (`s ↦ -s`) via `(x, y) ↦ (-x, i * y)`.
-/

namespace MordellQCurve

/-- Short Weierstrass model `y^2 = x^3 - 3 c^2 W^2 x + 2 c^2 Y s` over a ring `R`. -/
def curve {R : Type*} [CommRing R] (c W Y s : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -3 * c ^ 2 * W ^ 2
  a₆ := 2 * c ^ 2 * Y * s

theorem c4_eq {R : Type*} [CommRing R] (c W Y s : R) :
    (curve c W Y s).c₄ = 144 * c ^ 2 * W ^ 2 := by
  simp [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem c6_eq {R : Type*} [CommRing R] (c W Y s : R) :
    (curve c W Y s).c₆ = -1728 * c ^ 2 * Y * s := by
  simp [curve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  ring

/-- The discriminant is `-1728 * c^4`, independent of `D`, `Y`, `W`, and every
moving prime divisor of `Y`. -/
theorem discriminant_eq {R : Type*} [CommRing R] {c W D Y s : R}
    (hs : s ^ 2 = D) (heq : c ^ 2 * W ^ 6 + 1 = D * Y ^ 2) :
    (curve c W Y s).Δ = -1728 * c ^ 4 := by
  have h1 : (curve c W Y s).Δ =
      -1728 * c ^ 4 * (D * Y ^ 2 - c ^ 2 * W ^ 6) := by
    simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    linear_combination -1728 * c ^ 4 * Y ^ 2 * hs
  rw [h1]
  linear_combination 1728 * c ^ 4 * heq

/-- Over a field where `1728 * c^4 ≠ 0`, the `j`-invariant equals `-1728 * (c * W^3)^2`. -/
theorem j_invariant_eq {K : Type*} [Field K] {c W D Y s : K}
    (hs : s ^ 2 = D) (heq : c ^ 2 * W ^ 6 + 1 = D * Y ^ 2)
    (hΔ : (curve c W Y s).Δ ≠ 0) :
    (curve c W Y s).c₄ ^ 3 / (curve c W Y s).Δ = -1728 * (c * W ^ 3) ^ 2 := by
  rw [c4_eq, discriminant_eq hs heq]
  have hne : (-1728 : K) * c ^ 4 ≠ 0 := by
    rwa [← discriminant_eq hs heq]
  have h1728 : (1728 : K) ≠ 0 := by
    intro h; apply hne; simp [h]
  have hc : c ≠ 0 := by
    intro h; apply hne; simp [h]
  field_simp [hne, h1728, hc]
  ring

/-- Q-curve isomorphism over `K(i)` (`i^2 = -1`): the map `(x, y) ↦ (-x, i * y)`
identifies `curve c W Y s` with its Galois conjugate `curve c W Y (-s)`. -/
theorem q_curve_isomorphism {R : Type*} [CommRing R] {c W Y s i x y : R}
    (hi : i ^ 2 = -1) :
    (i * y) ^ 2 = (-x) ^ 3 + (-3 * c ^ 2 * W ^ 2) * (-x) + 2 * c ^ 2 * Y * (-s) ↔
    y ^ 2 = x ^ 3 + (-3 * c ^ 2 * W ^ 2) * x + 2 * c ^ 2 * Y * s := by
  have hL : (i * y) ^ 2 = -(y ^ 2) := by linear_combination y ^ 2 * hi
  have hR : (-x) ^ 3 + (-3 * c ^ 2 * W ^ 2) * (-x) + 2 * c ^ 2 * Y * (-s) =
      -(x ^ 3 + (-3 * c ^ 2 * W ^ 2) * x + 2 * c ^ 2 * Y * s) := by ring
  rw [hL, hR, neg_inj]

#print axioms discriminant_eq
#print axioms j_invariant_eq
#print axioms q_curve_isomorphism

end MordellQCurve
