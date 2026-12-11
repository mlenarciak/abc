import Mathlib.Tactic

namespace BenchmarkSquareHit

/-- Two hits in a divisibility chain force the square to divide a signed
neighbor of the quotient. The proof cancels by subtracting the two hits. -/
theorem square_neighbor {p x k : ℕ} (hp : p.Prime) (ho : 2 < p) (hk : 1 < k)
    (first : p^2 ∣ 1+169*x^2) (second : p^2 ∣ 1+169*(x*k)^2) :
    p^2 ∣ k-1 ∨ p^2 ∣ k+1 := by
  have hsub := Nat.dvd_sub (dvd_mul_of_dvd_left first (k^2)) second
  have e : (1+169*x^2)*k^2 - (1+169*(x*k)^2) = (k-1)*(k+1) := by
    obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
    rw [Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [e] at hsub
  by_cases h : p ∣ k-1
  · have hn : ¬ p ∣ k+1 := by
      intro h'
      have htwo := Nat.dvd_sub h' h
      rw [show k+1-(k-1)=2 by omega] at htwo
      have := Nat.le_of_dvd (by decide : 0<2) htwo
      omega
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right hsub)
  · exact Or.inr (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left hsub)

/-- The gap itself excludes an exceptional second hit, even without using
the lower size bound supplied by the first value. -/
theorem gap {p x k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 0 < x) (hk : 1 < k)
    (first : p^2 ∣ 1+169*x^2) (second : p^2 ∣ 1+169*(x*k)^2) :
    p^2 ≤ k+1 ∧ p^4 < (x*k)^3 := by
  have h : p^2 ≤ k+1 := by
    rcases square_neighbor hp (by omega) hk first second with h | h
    · have := Nat.le_of_dvd (by omega : 0 < k-1) h
      omega
    · exact Nat.le_of_dvd (by omega) h
  have hp2 : 2*p ≤ k := by nlinarith [Nat.mul_self_le_mul_self hp5]
  have hlin : p^2 ≤ 2*k := by omega
  have hsq := Nat.pow_le_pow_left hlin 2
  have hbig : 4*k^2 < k^3 := by
    have := Nat.mul_lt_mul_of_pos_right (by omega : 4 < k) (by positivity : 0 < k^2)
    nlinarith only [this]
  have hprod : k ≤ x*k := by nlinarith only [Nat.mul_le_mul_right k hx]
  exact ⟨h,lt_of_lt_of_le (by nlinarith only [hsq,hbig] : p^4 < k^3)
    (Nat.pow_le_pow_left hprod 3)⟩

private theorem binomial_first_order (n : ℕ) (a p : ℤ) :
    ∃ z : ℤ, (1+a*p^2)^n = 1+(n : ℤ)*a*p^2+z*p^4 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z+(n : ℤ)*a^2+z*a*p^2, ?_⟩
    rw [pow_succ, hz, Nat.cast_succ]
    ring

/-- The first two nonconstant terms of the Fermat power at a square hit.
The fourth-modulus congruence uses only the displayed integer identities. -/
theorem square_hit_mod_fourth (h : ℕ) (p s u : ℤ)
    (hp : p = 4*(h : ℤ)+1) (hhit : u^2+1 = 2*s*p^2) :
    Int.ModEq (p^4) (u^(4*h)) (1+s*p^2-s*p^3) := by
  have hneg : u^2 = -(1+(-2*s)*p^2) := by linear_combination hhit
  have hfour : u^4 = (1+(-2*s)*p^2)^2 := by
    calc
      u^4 = (u^2)^2 := by ring
      _ = (1+(-2*s)*p^2)^2 := by rw [hneg]; ring
  have heven : u^(4*h) = (1+(-2*s)*p^2)^(2*h) := by
    rw [pow_mul, hfour, ← pow_mul]
  obtain ⟨z, hz⟩ := binomial_first_order (2*h) (-2*s) p
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-z, ?_⟩
  rw [heven, hz, hp]
  push_cast
  ring

/-- Clearing the denominator of the neighboring unit gives an exact multiple
of the square of the half-cofactor. -/
theorem neighbor_fourth_identity (u K : ℤ) (hu : u^2 + 1 = 2*K) :
    (u+1)^4 - (1-4*K*u)*(u-1)^4 = 16*u*K^2*(K-2*u+2) := by
  have h₁ : (u+1)^4 - (u-1)^4 = 16*u*K := by linear_combination 8*u*hu
  have h₂ : (u-1)^2 = 2*(K-u) := by linear_combination hu
  have h₃ : (u-1)^4 + 4 = 4*K*(K-2*u+2) := by
    rw [show (u-1)^4 = ((u-1)^2)^2 by ring, h₂]
    linear_combination 4*hu
  linear_combination h₁ + 4*K*u*h₃

/-- An exponent pair in the kernel of evaluation at a square root of -1
has norm divisible by the modulus. -/
theorem exponent_norm_dvd {m u r t : ℤ} (hu : m ∣ u^2+1) (hr : m ∣ r+u*t) :
    m ∣ r^2+t^2 := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hr
  refine ⟨a*t^2 + b*(r-u*t), ?_⟩
  linear_combination t^2*ha + (r-u*t)*hb

/-- The kernel of r+ut is stable under a quarter turn exactly when its slope
is a square root of -1. -/
theorem kernel_rotation_iff (m u : ℤ) :
    (∀ r t : ℤ, m ∣ r+u*t → m ∣ -t+u*r) ↔ m ∣ u^2+1 := by
  constructor
  · intro h
    have hr := h (-u) 1 (by simp)
    obtain ⟨k, hk⟩ := hr
    exact ⟨-k, by linear_combination -hk⟩
  · intro hu r t hr
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hr
    refine ⟨u*b-t*a, ?_⟩
    linear_combination u*hb - t*ha

/-- Exact defect of the truncated logarithmic slope after clearing 3u. -/
theorem logarithmic_slope_defect (u K : ℤ) (hu : u^2+1 = 2*K) :
    (2*K^2+3*K-3)^2+(3*u)^2 = K^2*(4*K^2+12*K-3) := by
  linear_combination 9*hu

/-- Multiplication by u+(K-1)i clears the first two levels of the
logarithmic lift. After division by K² the slope modulo K is 2u. -/
theorem lift_after_gaussian_square (u K x y : ℤ) (hu : u^2+1 = 2*K) :
    3*u*(u*x-(K-1)*y) + (2*K^2+3*K-3)*((K-1)*x+u*y) =
      K^2*((1+2*K)*x + 2*u*y) := by
  linear_combination 3*x*hu

/-- At the next level the residual linear constraint forces a weighted norm
to be divisible by the modulus. -/
theorem residual_norm_dvd {m u x y : ℤ} (hu : m ∣ u^2+1) (hx : m ∣ x+2*u*y) :
    m ∣ x^2+4*y^2 := by
  have hx' : m ∣ x+u*(2*y) := by
    rwa [show x+u*(2*y)=x+2*u*y by ring]
  simpa only [show x^2+4*y^2=x^2+(2*y)^2 by ring] using exponent_norm_dvd hu hx'

/-- Scaled sixth-order Taylor coefficients for the local weighted slope.
The first identity isolates its denominator. The second isolates the first
term left after subtracting twice that denominator from the numerator. -/
theorem weighted_logarithm_jets (z : ℤ) :
    let C := 5040 + 2520*z^2 + 210*z^4 + 7*z^6
    let F := 5040 - 840*z^2 + 210*z^4 - 61*z^6
    (z^8 ∣ C*F - 5040^2 - 8467200*z^2 - 80640*z^6) ∧
    (z^8 ∣ 5040*(C-F) - 2*(C*F-5040^2) - 181440*z^6) := by
  dsimp only
  constructor
  · exact ⟨-427*z^4-11340*z^2-115500, by ring⟩
  · exact ⟨854*z^4+22680*z^2+231000, by ring⟩

/-- A prime in the square part of a fifth-power cofactor contributes ten powers
to the original integer. The divisibility identity holds for any divisor. -/
theorem tenth_power_of_fifth_cofactor {q p c d z t : ℕ}
    (hq : q = p^2 * c^5) (hc : c = d * z^2) (ht : t ∣ z) : t^10 ∣ q := by
  obtain ⟨k, rfl⟩ := ht
  refine ⟨p^2 * d^5 * k^10, ?_⟩
  rw [hq, hc]
  ring

/-- On every benchmark row, removing any square leaves cofactor 2 modulo 3. -/
theorem square_removal_mod_three (b : ℕ) (m P : ℤ)
    (h : (13 * 29^b : ℤ)^2 + 1 = m * P^2) : (m : ZMod 3) = 2 := by
  have hmod := congrArg (fun n : ℤ => (n : ZMod 3)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat] at hmod
  have hu : (13 * 29^b : ZMod 3) ≠ 0 :=
    mul_ne_zero (by decide) (pow_ne_zero _ (by decide))
  have squares : ∀ a : ZMod 3, a ≠ 0 → a^2 + 1 = 2 := by decide
  rw [squares _ hu] at hmod
  have units : ∀ a b : ZMod 3, 2 = a * b^2 → a = 2 := by decide
  exact units _ _ hmod

/-- Fixed divisor of the factors in one residue class of an integer-valued shift.
The evaluation point is arbitrary in that class, including negative inputs. -/
theorem residue_block_fixed_divisor (a step t : ℤ) (k : ℕ) :
    step^k * (k.factorial : ℤ) ∣
      ∏ j ∈ Finset.range k, ((a + step*t) - (a + step*(j : ℤ))) := by
  obtain ⟨w, hw⟩ := Nat.factorial_coe_dvd_prod k (-t)
  refine ⟨(-1 : ℤ)^k*w, ?_⟩
  calc
    _ = ∏ j ∈ Finset.range k, ((-1)*step) * ((-t) + (j : ℤ)) := by
      apply Finset.prod_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow, hw]
      ring

/-- In the two Laurent tails of p²c⁵ = Q, lower univariate powers
stay in the chosen band and occur before their pivot in the outward ordering. -/
theorem fifth_shift_tail_degrees (a b j : ℤ) :
    (0 ≤ a → a ≤ 4 → 0 ≤ j → j < b →
      -8 ≤ 5*j-2*a ∧ 5*j-2*a < 5*b-2*a) ∧
    (0 ≤ b → b ≤ 1 → 0 ≤ j → j < a →
      5*b-2*a < 5*b-2*j ∧ 5*b-2*j ≤ 5) := by
  constructor <;> omega

end BenchmarkSquareHit

#print axioms BenchmarkSquareHit.square_neighbor
#print axioms BenchmarkSquareHit.gap

#print axioms BenchmarkSquareHit.square_hit_mod_fourth

#print axioms BenchmarkSquareHit.neighbor_fourth_identity
#print axioms BenchmarkSquareHit.exponent_norm_dvd
#print axioms BenchmarkSquareHit.kernel_rotation_iff
#print axioms BenchmarkSquareHit.logarithmic_slope_defect
#print axioms BenchmarkSquareHit.lift_after_gaussian_square
#print axioms BenchmarkSquareHit.residual_norm_dvd
#print axioms BenchmarkSquareHit.weighted_logarithm_jets
#print axioms BenchmarkSquareHit.tenth_power_of_fifth_cofactor
#print axioms BenchmarkSquareHit.square_removal_mod_three
#print axioms BenchmarkSquareHit.residue_block_fixed_divisor
#print axioms BenchmarkSquareHit.fifth_shift_tail_degrees
