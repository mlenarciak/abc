import WeightedDefs

/-! Algebra of the moving-prime count on a dyadic shell and an exact
exception for the signed integer row. The counting estimates enter as
inequalities for exponents measured in powers of the shell height. -/

namespace MovingPrimeBounds

/-- The product of the three smallest individual radicals has fourth power
at most the cube of the product of all four. -/
theorem radical_triple {a b c d : ℕ} (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    (a * b * c) ^ 4 ≤ (a * b * c * d) ^ 3 := by
  have h : a * b * c ≤ d ^ 3 := by
    simpa [pow_succ] using Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  calc
    (a * b * c) ^ 4 = (a * b * c) ^ 3 * (a * b * c) := by ring
    _ ≤ (a * b * c) ^ 3 * d ^ 3 := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- Write v, j, t for the base-H exponents of V, J and the retained triple
radical. The lattice estimate has exponent max v (j-2), while the ternary
estimate has exponent max 1 (t-1). -/
theorem support_crossover {v j t : ℝ} (support : j + v ≤ 4) (triple : 4*t ≤ 3*j) :
    min (max v (j-2)) (max 1 (t-1)) ≤ max (8/7) (j-2) := by
  by_cases hv : v ≤ 8/7
  · exact (min_le_left _ _).trans (max_le_max_right _ hv)
  · apply (min_le_right _ _).trans
    apply (max_le (by norm_num : (1:ℝ) ≤ 8/7) (by linarith)).trans
    exact le_max_left _ _

/-- Balancing the linear-radical and squarefree-kernel bounds on the
h-shell of exponent b. Their variable terms agree at b=(4+ε)/3. -/
theorem shell_cutoff (b ε : ℝ) :
    min (max (8/7) (b-ε)) (4-2*b) ≤ max (8/7) ((4-2*ε)/3) := by
  by_cases hb : b ≤ (4+ε)/3
  · exact (min_le_left _ _).trans (max_le_max_left _ (by linarith))
  · exact (min_le_right _ _).trans ((by linarith : 4-2*b ≤ (4-2*ε)/3).trans
      (le_max_right _ _))

/-- The two input bounds attain the cutoff for a shell exponent in [0,2].
The constant term becomes decisive at ε=2/7. -/
theorem shell_cutoff_attained {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ b ∈ Set.Icc (0:ℝ) 2,
      min (max (8/7) (b-ε)) (4-2*b) = max (8/7) ((4-2*ε)/3) := by
  by_cases he : ε ≤ 2/7
  · refine ⟨(4+ε)/3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [show (4+ε)/3-ε = (4-2*ε)/3 by ring,
      show 4-2*((4+ε)/3) = (4-2*ε)/3 by ring, max_eq_right (by linarith)]
    exact min_self _
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [max_eq_left (by linarith : 0-ε ≤ 8/7),
      max_eq_left (by linarith : (4-2*ε)/3 ≤ 8/7), min_eq_left (by norm_num)]

/-- The cutoff gives the stated power for every shell height H ≥ 1. -/
theorem shell_power (b ε : ℝ) {H : ℝ} (hH : 1 ≤ H) :
    H ^ min (max (8/7) (b-ε)) (4-2*b) ≤ H ^ max (8/7) ((4-2*ε)/3) :=
  Real.rpow_le_rpow_of_exponent_le hH (shell_cutoff b ε)

open WeightedABC

/-- The large square divisor is prime, with the quartic cofactor coprime to it. -/
theorem witness_quartic :
    Nat.Prime 1016489 ∧
    32195^4 + 18349^4 = (1016489 : ℕ)^2 * (2*17*33809) ∧
    Nat.Coprime 1016489 (2*17*33809) := by
  exact ⟨by norm_num, by decide, by decide⟩

theorem witness_values : J 32195 18349 = 318999325223670 ∧ D 32195 18349 = 1149506 := by
  constructor
  · rw [J, Nat.radical_eq_prod_primeFactors]
    change ∏ p ∈ (2^5 * 3^5 * 5 * 7 * 13 * 23 * 43 * 47 * 59 * 137 * 311 : ℕ).primeFactors,
      p = 318999325223670
    simp (disch := decide) only [Nat.primeFactors_mul, Nat.primeFactors_pow]
    simp (disch := norm_num) only [Nat.Prime.primeFactors]
    decide
  · change FreshFactor.sf (32195^4 + 18349^4) = 2*17*33809
    apply FreshFactor.kernel_of_repr (z := 1016489) (by decide) _ witness_quartic.2.1.symm
    apply (Nat.squarefree_mul (by decide)).2
    exact ⟨(Nat.squarefree_mul (by decide)).2
      ⟨Nat.prime_two.prime.squarefree, (show Nat.Prime 17 by norm_num).prime.squarefree⟩,
      (show Nat.Prime 33809 by norm_num).prime.squarefree⟩

/-- The pair is admissible and its actual W lies strictly below the
fourth-power threshold with exponent loss 1/16. -/
theorem witness_exception :
    Allowed 32195 18349 ∧ W 32195 18349 < (32195 : ℝ) ^ (4 - (1:ℝ)/16) := by
  constructor
  · norm_num [Allowed, Nat.Coprime, Nat.gcd, Nat.odd_iff]
  · have hs : W 32195 18349 ^ 2 = 116974385195800681109008318270163400 := by
      rw [W, witness_values.1, witness_values.2, mul_pow, Real.sq_sqrt (by positivity)]
      norm_num
    apply lt_of_pow_lt_pow_left₀ 16 (by positivity)
    rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul, hs]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 32195)]
    norm_num

/-- The selected sign of an imaginary coefficient or of a local root of -1. -/
def signed {R : Type*} [Neg R] (flip : Bool) (x : R) : R :=
  if flip then -x else x

/-- Evaluate the conjugate of (1+i)(1±4i)(5±16i) modulo p at i=j.
The exponent k represents the four possible Gaussian unit factors. -/
def conjugateResidue {p : ℕ} (j : ZMod p) (e f : Bool) (k : Fin 4) : ZMod p :=
  j ^ k.val * (1-j) * (1-signed e 4*j) * (5-signed f 16*j)

/-- Each oriented local root kills its own chosen Gaussian prime. The
symbols of 1+i are negative at both primes, so their product is positive. -/
theorem gaussian_roots :
    Nat.Prime 17 ∧ Nat.Prime 281 ∧ 1^2 + 4^2 = (17:ℕ) ∧
    5^2 + 16^2 = (281:ℕ) ∧ (17*281:ℕ) % 3 = 1 ∧
    ∀ e : Bool,
      (signed e (4 : ZMod 17))^2 = -1 ∧
      1 + signed e 4 * signed e (4 : ZMod 17) = 0 ∧
      (1 + signed e (4 : ZMod 17))^8 = -1 ∧
      (signed e (228 : ZMod 281))^2 = -1 ∧
      5 + signed e 16 * signed e (228 : ZMod 281) = 0 ∧
      (1 + signed e (228 : ZMod 281))^140 = -1 := by
  exact ⟨by norm_num, by norm_num, by decide, by decide, by decide, by decide +kernel⟩

/-- Both Euler powers equal -1 for each of the four branch choices and
each unit. The same branch is used in the polynomial at both primes. -/
theorem gaussian_euler_obstruction (e f : Bool) (k : Fin 4) :
    (conjugateResidue (signed e (4 : ZMod 17)) e f k)^8 = -1 ∧
    (conjugateResidue (signed f (228 : ZMod 281)) e f k)^140 = -1 := by
  revert e f k
  decide +kernel

/-- In particular no Gaussian branch and unit make the two residues squares
simultaneously. This is the finite local obstruction for the candidate 17·281. -/
theorem gaussian_no_simultaneous_square :
    ¬ ∃ (e f : Bool) (k : Fin 4) (x : ZMod 17) (y : ZMod 281),
      x^2 = conjugateResidue (signed e 4) e f k ∧
      y^2 = conjugateResidue (signed f 228) e f k := by
  rintro ⟨e, f, k, x, _, hx, _⟩
  have h := (gaussian_euler_obstruction e f k).1
  rw [← hx, ← pow_mul] at h
  have hn : ∀ a : ZMod 17, a^(2*8 : ℕ) ≠ -1 := by decide
  exact hn x h

/-- Polynomial square factor of the third pair before the common divisor eight is removed. -/
theorem tripling_quartic_square (a b : ℤ) :
    (a * (a^8 - 6*a^4*b^4 - 3*b^8))^4 +
        (b * (3*a^8 + 6*a^4*b^4 - b^8))^4 =
      (a^4 + b^4) * (a^16 + 28*a^12*b^4 + 6*a^8*b^8 + 28*a^4*b^12 + b^16)^2 := by
  ring

/-- A represented prime kernel at which the proposed single-prime bit is one. -/
theorem represented_kernel_313 :
    Allowed 5 1 ∧ Nat.Prime 313 ∧ (5 : ℕ)^4 + 1 = 2*313 ∧
      ((313 - 1) / 8 : ℕ) % 2 = 1 ∧
      (241795 : ℕ)^4 + 146953^4 = 2*313*2491034209^2 := by
  refine ⟨?_, by norm_num, by decide, by decide, by decide⟩
  norm_num [Allowed, Nat.Coprime, Nat.gcd, Nat.odd_iff]

/-- In a shell of exponent b, a kernel count with exponent t gives the second term.
The worst crossover occurs at 4t/(1+2t). -/
theorem kernel_sieve_crossover (t b : ℝ) (ht : 0 ≤ t) :
    min b ((4 - 2*b)*t) ≤ 4*t/(1 + 2*t) := by
  have hd : 0 < 1 + 2*t := by linarith
  by_cases hb : b ≤ 4*t/(1 + 2*t)
  · exact (min_le_left _ _).trans hb
  · apply (min_le_right _ _).trans
    rw [le_div_iff₀ hd]
    have h := (div_lt_iff₀ hd).mp (lt_of_not_ge hb)
    nlinarith [mul_nonneg ht (le_of_lt (sub_pos.mpr h))]

end MovingPrimeBounds

#print axioms MovingPrimeBounds.radical_triple
#print axioms MovingPrimeBounds.support_crossover
#print axioms MovingPrimeBounds.shell_cutoff
#print axioms MovingPrimeBounds.shell_cutoff_attained
#print axioms MovingPrimeBounds.shell_power
#print axioms MovingPrimeBounds.witness_quartic
#print axioms MovingPrimeBounds.witness_values
#print axioms MovingPrimeBounds.witness_exception

#print axioms MovingPrimeBounds.gaussian_roots
#print axioms MovingPrimeBounds.gaussian_euler_obstruction
#print axioms MovingPrimeBounds.gaussian_no_simultaneous_square
#print axioms MovingPrimeBounds.tripling_quartic_square
#print axioms MovingPrimeBounds.represented_kernel_313
#print axioms MovingPrimeBounds.kernel_sieve_crossover
