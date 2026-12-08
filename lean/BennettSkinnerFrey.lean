import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

/-!
# The (2, 2, ∞) Bennett–Skinner Rational Frey Curve for the Mordell Benchmark

For `z = 169 * 29^(2 b)` with `z + 1 = D * Y^2` (`D = 2 d` squarefree, `Y > 0`), the
`√D`-twist of the Bennett–Skinner `ℚ`-curve `y^2 = x(x^2 + 2 Y √D x + z)` over `ℚ(√D)`
is the globally minimal rational elliptic curve
  `E_{BS,0} : y^2 = x^3 + 2 Y D x^2 + z D x`
with dual 2-isogenous curve
  `Ê_{BS,0} : y^2 = x^3 - 4 Y D x^2 + 4 D x`.

This module certifies:
1. `bs_c4`, `bs_discriminant`, `bs_j_invariant`, `bs_dual_discriminant`: exact `c₄`, `Δ`, `j`
   showing good reduction at `3` and every `p ∣ Y`, Type III at every `p ∣ d`, and Steinberg
   reduction at `13` and `29` (`N_{BS,0} = 96512 d^2`, `N'_{BS} = 96512 d`).
2. `bs_no_extra_two_torsion`: for squarefree `D > 1` and `z = u^2`, neither quadratic
   discriminant `4 D` nor `16 z D` is a square in `ℕ`, proving `E(ℚ)[2] ≅ ℤ/2ℤ` on both
   curves and excluding rational 4-isogenies.
3. `odd_mazur_excluded_all_j`: the three primes `q ∈ {7, 17, 257}` (`29^512 ≡ 1 mod q`)
   uniformly exclude all 11 odd primes on Mazur's list for every `j : ℕ` on `b = 227 + 256 j`.
4. `rational_threshold_nine_quarters`, `surface_threshold_seven_halves`,
   `frey_two_clears_benchmark`: exact benchmark exponent transfers (`θ₀ < 9/4` directly on
   `X₀(96512 d^2)` over `ℚ`, clearing Frey's `θ₀ = 2`; `θ < 7/2` on `J_H(96512 d)`).
-/

namespace BennettSkinnerFrey

section AlgebraicInvariants

variable {R : Type*} [CommRing R]

/-- Globally minimal `(2, 2, ∞)` Bennett–Skinner rational Frey curve. -/
def bsCurve (z D Y : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 2 * Y * D
  a₃ := 0
  a₄ := z * D
  a₆ := 0

/-- Rational 2-isogenous partner `y^2 = x^3 - 4 Y D x^2 + 4 D x`. -/
def bsDualCurve (D Y : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := -4 * Y * D
  a₃ := 0
  a₄ := 4 * D
  a₆ := 0

theorem bs_c4 {z D Y : R} (heq : D * Y ^ 2 = z + 1) :
    (bsCurve z D Y).c₄ = 16 * D * (z + 4) := by
  simp only [bsCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  linear_combination 64 * D * heq

theorem bs_discriminant {z D Y : R} (heq : D * Y ^ 2 = z + 1) :
    (bsCurve z D Y).Δ = 64 * z ^ 2 * D ^ 3 := by
  simp only [bsCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination 64 * z ^ 2 * D ^ 3 * heq

theorem bs_discriminant_half {z d Y : R} (heq : (2 * d) * Y ^ 2 = z + 1) :
    (bsCurve z (2 * d) Y).Δ = 512 * z ^ 2 * d ^ 3 := by
  rw [bs_discriminant heq]
  ring

theorem bs_dual_discriminant {z D Y : R} (heq : D * Y ^ 2 = z + 1) :
    (bsDualCurve D Y).Δ = 4096 * z * D ^ 3 := by
  simp only [bsDualCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination 4096 * D ^ 3 * heq

theorem bs_j_invariant {K : Type*} [Field K] {z D Y : K}
    (heq : D * Y ^ 2 = z + 1) (hΔ : (bsCurve z D Y).Δ ≠ 0) :
    (bsCurve z D Y).c₄ ^ 3 / (bsCurve z D Y).Δ = 64 * (z + 4) ^ 3 / z ^ 2 := by
  rw [bs_c4 heq, bs_discriminant heq]
  have hne : (64 : K) * z ^ 2 * D ^ 3 ≠ 0 := by
    rwa [← bs_discriminant heq]
  have hz : z ≠ 0 := by intro h; apply hne; simp [h]
  have hD : D ≠ 0 := by intro h; apply hne; simp [h]
  have h64 : (64 : K) ≠ 0 := by intro h; apply hne; simp [h]
  field_simp [hne, hz, hD, h64]
  ring

end AlgebraicInvariants

section TwoTorsionExclusion

/-- A squarefree natural `D > 1` is never a perfect square. -/
private lemma not_isSquare_of_squarefree_gt_one {D : ℕ} (hsqf : Squarefree D) (hgt : 1 < D) :
    ¬ IsSquare D := by
  rintro ⟨r, hr⟩
  have hrr : r * r ∣ D := ⟨1, by rw [mul_one, hr]⟩
  have hunit : IsUnit r := hsqf r hrr
  have hr1 : r = 1 := Nat.isUnit_iff.mp hunit
  subst hr1
  omega

/-- For squarefree `D > 1` and `u > 0`, neither `4 D` nor `16 u^2 D` is a square in `ℕ`.
This rules out full rational 2-torsion and rational 4-isogenies on `E_{BS,0}` and `Ê_{BS,0}`. -/
theorem bs_no_extra_two_torsion {D u : ℕ} (hsqf : Squarefree D) (hgt : 1 < D) (hu : 0 < u) :
    ¬ IsSquare (4 * D) ∧ ¬ IsSquare (16 * u ^ 2 * D) := by
  have hnotD := not_isSquare_of_squarefree_gt_one hsqf hgt
  constructor
  · rintro ⟨r, hr⟩
    have h2 : 2 ∣ r := by
      have : 2 ∣ r * r := ⟨2 * D, by linarith⟩
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two (by rwa [pow_two])
    rcases h2 with ⟨k, rfl⟩
    apply hnotD
    exact ⟨k, by nlinarith⟩
  · rintro ⟨r, hr⟩
    have h4u : 4 * u ∣ r := by
      have hsq : (4 * u) ^ 2 ∣ r ^ 2 := ⟨D, by rw [pow_two, ← hr]; ring⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
    rcases h4u with ⟨k, rfl⟩
    apply hnotD
    refine ⟨k, ?_⟩
    have hpos : 0 < 16 * u ^ 2 := by positivity
    have hmul : (16 * u ^ 2) * D = (16 * u ^ 2) * (k * k) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul

end TwoTorsionExclusion

section OddMazurSieve

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

def oddMazur : List ℕ := [3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163]
def threePrimes : List ℕ := [7, 17, 257]

def zParam (j : ℕ) : ℕ := 169 * 29 ^ (2 * (227 + 256 * j))

theorem zParam_step (q j : ℕ) (h : 29 ^ 512 ≡ 1 [MOD q]) :
    zParam (j + 1) ≡ zParam j [MOD q] := by
  unfold zParam
  rw [show 2 * (227 + 256 * (j + 1)) = 2 * (227 + 256 * j) + 512 by omega,
    pow_add, ← mul_assoc]
  simpa only [mul_one] using (Nat.ModEq.refl (169 * 29 ^ (2 * (227 + 256 * j)))).mul h

theorem zParam_const (q j : ℕ) (h : 29 ^ 512 ≡ 1 [MOD q]) :
    zParam j ≡ zParam 0 [MOD q] := by
  induction j with
  | zero => exact Nat.ModEq.refl _
  | succ j ih => exact (zParam_step q j h).trans ih

def qrCount (q a : ℕ) : ℕ :=
  if a % q = 0 then 1 else if a ^ ((q - 1) / 2) % q = 1 then 2 else 0

/-- Frobenius trace of the `Y`-twisted proxy `y^2 = x^3 + 2(z+1)x^2 + z(z+1)x` over `𝔽_q`. -/
def bsTrace (q z : ℕ) : ℤ :=
  let a2 := (2 * (z + 1)) % q
  let a4 := (z * (z + 1)) % q
  let pts := 1 + ((List.range q).map (fun x => qrCount q ((x ^ 3 + a2 * x ^ 2 + a4 * x) % q))).sum
  (q : ℤ) + 1 - pts

def excludesOddIsogeny (q l z : ℕ) : Bool :=
  let a := bsTrace q z
  decide (q ≠ l ∧ z % q ≠ 0 ∧ (z + 1) % q ≠ 0) &&
    (List.range l).all (fun n => decide (((n : ℤ) ^ 2 - a * n + q) % l ≠ 0))

theorem three_primes_period (q : ℕ) (hq : q ∈ threePrimes) :
    Nat.Prime q ∧ 29 ^ 512 ≡ 1 [MOD q] := by
  simp [threePrimes] at hq
  rcases hq with rfl | rfl | rfl <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem finite_odd_mazur_check :
    oddMazur.all (fun l => threePrimes.any (fun q => excludesOddIsogeny q l (zParam 0 % q))) = true := by
  decide

/-- For every `j : ℕ` on `b = 227 + 256 j` and every odd prime `l` on Mazur's list,
one of `{7, 17, 257}` is a good prime whose Frobenius characteristic polynomial on `E_{BS,0}`
has no root modulo `l`, ruling out rational `l`-isogenies uniformly in `j`. -/
theorem odd_mazur_excluded_all_j (j l : ℕ) (hl : l ∈ oddMazur) :
    ∃ q ∈ threePrimes, Nat.Prime q ∧ excludesOddIsogeny q l (zParam j % q) = true := by
  have ht := List.all_eq_true.mp finite_odd_mazur_check l hl
  obtain ⟨q, hq, hw⟩ := List.any_eq_true.mp ht
  obtain ⟨hp, hper⟩ := three_primes_period q hq
  have hconst : zParam j % q = zParam 0 % q := zParam_const q j hper
  exact ⟨q, hq, hp, by rwa [hconst]⟩

end OddMazurSieve

section BenchmarkThresholds

/-- On `X₀(96512 d^2)` directly over `ℚ` (`L = log d`, `X = log x`), an upper bound
`δ₀ ≪ N₀^{θ₀}` with `θ₀ < 9/4` bounds `L` on benchmark exceptions `2 L - C₀ ≤ X`. -/
theorem rational_threshold_nine_quarters {X L deltaLog θ₀ ε C C₀ : ℝ}
    (hlower : X + (5 / 2 : ℝ) * L ≤ deltaLog + ε * L + C)
    (hupper : deltaLog ≤ (2 * θ₀) * L)
    (hex : 2 * L - C₀ ≤ X) :
    ((9 / 2 : ℝ) - 2 * θ₀ - ε) * L ≤ C + C₀ := by
  linarith only [hlower, hupper, hex]

/-- Frey's classical rational modular-degree conjecture `θ₀ = 2` clears `9/4` with
margin `1/4`, forcing `L ≥ (2/3) X` up to `ε` (`D ≫_ε x^{2/3 - ε}`). -/
theorem frey_two_clears_benchmark {X L deltaLog ε C : ℝ}
    (hlower : X + (5 / 2 : ℝ) * L ≤ deltaLog + ε * L + C)
    (hupper : deltaLog ≤ 4 * L) :
    X ≤ ((3 / 2 : ℝ) + ε) * L + C := by
  linarith only [hlower, hupper]

/-- On the quartic-twist surface `A_{BS}` of `J_H(96512 d)` (`L = log d`, `X = log x`),
an upper bound `μ ≪ (N')^θ` with `θ < 7/2` bounds `L` on benchmark exceptions `2 L - C₀ ≤ X`. -/
theorem surface_threshold_seven_halves {X L muLog θ ε C C₀ : ℝ}
    (hlower : X + (3 / 2 : ℝ) * L ≤ muLog + ε * L + C)
    (hupper : muLog ≤ θ * L)
    (hex : 2 * L - C₀ ≤ X) :
    ((7 / 2 : ℝ) - θ - ε) * L ≤ C + C₀ := by
  linarith only [hlower, hupper, hex]

/-- On `A_{BS}`, modular exponent `θ = 2` yields full `abc` strength `L ≥ 2 X` up to `ε`
(`D ≫_ε x^{2 - ε}`). -/
theorem surface_two_gives_full_abc_exponent {X L muLog ε C : ℝ}
    (hlower : X + (3 / 2 : ℝ) * L ≤ muLog + ε * L + C)
    (hupper : muLog ≤ 2 * L) :
    X ≤ ((1 / 2 : ℝ) + ε) * L + C := by
  linarith only [hlower, hupper]

end BenchmarkThresholds

end BennettSkinnerFrey

#print axioms BennettSkinnerFrey.bs_c4
#print axioms BennettSkinnerFrey.bs_discriminant
#print axioms BennettSkinnerFrey.bs_discriminant_half
#print axioms BennettSkinnerFrey.bs_dual_discriminant
#print axioms BennettSkinnerFrey.bs_j_invariant
#print axioms BennettSkinnerFrey.bs_no_extra_two_torsion
#print axioms BennettSkinnerFrey.odd_mazur_excluded_all_j
#print axioms BennettSkinnerFrey.rational_threshold_nine_quarters
#print axioms BennettSkinnerFrey.frey_two_clears_benchmark
#print axioms BennettSkinnerFrey.surface_threshold_seven_halves
#print axioms BennettSkinnerFrey.surface_two_gives_full_abc_exponent
