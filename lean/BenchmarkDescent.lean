import Mathlib.Tactic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! The rational twist of the benchmark model and a necessary size condition
for an exceptional prime. The second calculation uses the squarefree kernel
of the entire value, which can differ from its quotient by a single prime square. -/

namespace BenchmarkDescent

def rationalModel {R : Type*} [CommRing R] (c W D Y : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -3 * c ^ 2 * W ^ 2 * D
  a₆ := 2 * c ^ 2 * Y * D ^ 2

/-- Twisting the two short Weierstrass coefficients by s multiplies them by s² and s³. -/
theorem twist_coefficients {R : Type*} [CommRing R] {c W D Y s : R} (hs : s ^ 2 = D) :
    (rationalModel c W D Y).a₄ = s ^ 2 * (-3 * c ^ 2 * W ^ 2) ∧
    (rationalModel c W D Y).a₆ = s ^ 3 * (2 * c ^ 2 * Y * s) := by
  subst D
  constructor <;> dsimp [rationalModel] <;> ring

theorem rationalModel_c4 {R : Type*} [CommRing R] (c W D Y : R) :
    (rationalModel c W D Y).c₄ = 144 * c ^ 2 * W ^ 2 * D := by
  simp only [rationalModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem rationalModel_discriminant {R : Type*} [CommRing R] {c W D Y : R}
    (h : c ^ 2 * W ^ 6 + 1 = D * Y ^ 2) :
    (rationalModel c W D Y).Δ = -1728 * c ^ 4 * D ^ 3 := by
  have hone : D * Y ^ 2 - c ^ 2 * W ^ 6 = 1 := by rw [← h]; ring
  calc
    (rationalModel c W D Y).Δ =
        -1728 * c ^ 4 * D ^ 3 * (D * Y ^ 2 - c ^ 2 * W ^ 6) := by
      simp only [rationalModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    _ = _ := by rw [hone, mul_one]

theorem rationalModel_j {K : Type*} [Field K] [CharZero K] {c W D Y : K}
    (hc : c ≠ 0) (hD : D ≠ 0) (h : c ^ 2 * W ^ 6 + 1 = D * Y ^ 2) :
    (rationalModel c W D Y).c₄ ^ 3 / (rationalModel c W D Y).Δ =
      -1728 * (c * W ^ 3) ^ 2 := by
  rw [rationalModel_c4, rationalModel_discriminant h]
  field_simp
  ring

/-- A large prime square in 169x²+1 forces the squarefree kernel D ≤ 170√x. -/
theorem exceptional_prime_bounds_kernel {x p D Y : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hD : Squarefree D) (hkernel : 169 * x ^ 2 + 1 = D * Y ^ 2)
    (hdiv : p ^ 2 ∣ 169 * x ^ 2 + 1) (hlarge : x ^ 3 ≤ p ^ 4) :
    D ^ 2 ≤ 170 ^ 2 * x := by
  have hpy : p ∣ Y := by
    by_contra hn
    have hcop := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).pow_right 2
    rw [hkernel] at hdiv
    have hsq : p * p ∣ D := by
      simpa only [pow_two] using hcop.dvd_of_dvd_mul_right hdiv
    exact hp.not_isUnit (hD p hsq)
  have hy : 0 < Y := by
    by_contra! h
    have hzero : Y = 0 := by omega
    simp [hzero] at hkernel
  have hbound : D * p ^ 2 ≤ 170 * x ^ 2 := calc
    D * p ^ 2 ≤ D * Y ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hy hpy) 2)
    _ = 169 * x ^ 2 + 1 := hkernel.symm
    _ ≤ 170 * x ^ 2 := by nlinarith
  apply Nat.le_of_mul_le_mul_right (c := x ^ 3) _ (by positivity)
  calc
    D ^ 2 * x ^ 3 ≤ D ^ 2 * p ^ 4 := Nat.mul_le_mul_left _ hlarge
    _ = (D * p ^ 2) ^ 2 := by ring
    _ ≤ (170 * x ^ 2) ^ 2 := Nat.pow_le_pow_left hbound 2
    _ = 170 ^ 2 * x * x ^ 3 := by ring

#print axioms twist_coefficients
#print axioms rationalModel_c4
#print axioms rationalModel_discriminant
#print axioms rationalModel_j
#print axioms exceptional_prime_bounds_kernel

end BenchmarkDescent
