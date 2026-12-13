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

/-- A root of the trace coefficient in every quotient where the square hit holds. -/
theorem moving_power_root {R : Type*} [CommRing R] (a g : R) (k : ℕ)
    (hit : (a * g ^ (4 * k + 3)) ^ 2 = -1) :
    (-(a * g ^ (4 * k + 2))) ^ (4 * k + 3) = a := by
  have hfour : (a * g ^ (4 * k + 3)) ^ 4 = 1 := by
    calc
      _ = ((a * g ^ (4 * k + 3)) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hit]; ring
  have hphase : (a * g ^ (4 * k + 3)) ^ (4 * k + 2) = -1 := by
    rw [pow_add, pow_mul, hfour, one_pow, one_mul, hit]
  have hmove (n : ℕ) : (a * g ^ n) ^ (n + 1) = a * (a * g ^ (n + 1)) ^ n := by
    simp only [mul_pow, ← pow_mul, pow_succ a n]
    rw [Nat.mul_comm n (n + 1)]
    ring
  have hodd : Odd (4 * k + 3) := ⟨2 * k + 1, by omega⟩
  rw [hodd.neg_pow, hmove (4 * k + 2), hphase]
  ring

/-- The moving prime cancels from the covolume after dividing the Gaussian image. -/
theorem normalized_image_index (c s p e n I : ℕ) (hp : 0 < p)
    (h : I * p ^ (2 * e + n) = c * (s * p ^ 2) ^ e * p ^ n) :
    I = c * s ^ e := by
  have heq : c * (s * p ^ 2) ^ e * p ^ n = c * s ^ e * p ^ (2 * e + n) := by
    rw [mul_pow, pow_add, pow_mul]; ring
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp _) (h.trans heq)

/-- A Gauss minimum estimate on the normalized lattice has a strict margin when B < A. -/
theorem normalized_minimum_ceiling (z G A B t : ℝ) (hG : 0 < G) (hA : 0 < A)
    (ht : 0 < t) (hBA : B < A) (hz : z ≤ G * (A * B) * t) :
    z / (A ^ 2 * t) < G := by
  apply (div_lt_iff₀ (mul_pos (sq_pos_of_pos hA) ht)).2
  have h := mul_pos (mul_pos (mul_pos hG hA) ht) (sub_pos.mpr hBA)
  nlinarith only [hz, h]

/-- A sign exponent at a prime of order divisible by four cannot agree with the sign at 5. -/
theorem incompatible_sign_exponents (n t h : ℕ) (oddAtFive : Odd n)
    (evenAtWitness : n = 2 * t + 4 * h) : False := by
  obtain ⟨k, hk⟩ := oddAtFive
  omega

/-- A missed order has a single prime power beyond both parts of the exponent test. -/
theorem prime_power_outside_order_test (L T bound smooth : ℕ) (miss : ¬ L ∣ T)
    (smallValues : ∀ n : ℕ, 0 < n → n ≤ bound → n ∣ T)
    (smallBases : ∀ q e : ℕ, q.Prime → q ≤ smooth → q ^ e ∣ L → q ^ e ∣ T) :
    ∃ q e : ℕ, q.Prime ∧ q ^ e ∣ L ∧ smooth < q ∧ bound < q ^ e := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at miss
  push Not at miss
  obtain ⟨q, e, hq, hL, hT⟩ := miss
  exact ⟨q, e, hq, hL, lt_of_not_ge (fun h => hT (smallBases q e hq h hL)),
    lt_of_not_ge (fun h => hT (smallValues _ (pow_pos hq.pos _) h))⟩

/-- A prime-power factor of the order survives in the gap between two hits
when its base is coprime to the stride of the progression. -/
theorem order_factor_dvd_return_gap {G : Type*} [CommGroup G] (a g : G)
    (b stride k q e : ℕ) (first : (a * g ^ b) ^ 4 = 1)
    (second : (a * g ^ (b + stride * k)) ^ 4 = 1)
    (factor : q ^ e ∣ orderOf (g ^ 4)) (coprime : Nat.Coprime q stride) :
    q ^ e ∣ k := by
  rw [pow_add, ← mul_assoc, mul_pow, first, one_mul] at second
  have hit : (g ^ 4) ^ (stride * k) = 1 := by
    simpa only [← pow_mul, Nat.mul_comm] using second
  exact (coprime.pow_left e).dvd_of_dvd_mul_left (factor.trans (orderOf_dvd_of_pow_eq_one hit))

/-- In the residue field at a prime of the imaginary coordinate, the norm stays nonzero. -/
theorem gaussian_coordinate_witness_misses_norm {F : Type*} [Field F] (A B X Y : F)
    (imaginaryPart : B * (X ^ 2 - Y ^ 2) - 2 * A * X * Y = 1)
    (vanishes : B = 0) : A ^ 2 + B ^ 2 ≠ 0 := by
  subst B
  intro normZero
  have hA : A = 0 := by simpa using normZero
  simp [hA] at imaginaryPart

/-- The two order-four subgroups can be different on an actual divisor of the 739 row. -/
theorem mixed_fourth_root_at_739 :
    (11 : ZMod 305) * 169 = 29 ∧ (11 : ZMod 305) ^ 2 = 121 ∧
    (11 : ZMod 305) ^ 4 = 1 ∧ (172 : ZMod 305) ^ 2 = -1 ∧
    (11 : ZMod 305) ≠ 172 ∧ (11 : ZMod 305) ≠ -172 ∧
    (121 : ZMod 305) ≠ 1 ∧ (121 : ZMod 305) ≠ -1 := by
  decide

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
#print axioms BenchmarkSquareHit.moving_power_root
#print axioms BenchmarkSquareHit.normalized_image_index
#print axioms BenchmarkSquareHit.normalized_minimum_ceiling
#print axioms BenchmarkSquareHit.incompatible_sign_exponents
#print axioms BenchmarkSquareHit.prime_power_outside_order_test
#print axioms BenchmarkSquareHit.order_factor_dvd_return_gap
#print axioms BenchmarkSquareHit.gaussian_coordinate_witness_misses_norm
#print axioms BenchmarkSquareHit.mixed_fourth_root_at_739
