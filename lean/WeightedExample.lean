import WeightedDefs

namespace WeightedABC

theorem example_values : J 7 1 = 42 ∧ D 7 1 = 2402 := by
  constructor
  · rw [J, Nat.radical_eq_prod_primeFactors]
    change ∏ p ∈ (2^4 * 3 * 7 : ℕ).primeFactors, p = 42
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow 2 (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
      (show Nat.Prime 7 by norm_num).primeFactors]
    decide
  · change FreshFactor.sf 2402 = 2402
    obtain ⟨z, hz, _⟩ := TriangleKernel.representation 2402
    have hs : Squarefree (2402 : ℕ) := by
      change Squarefree (2 * 1201 : ℕ)
      exact (Nat.squarefree_mul (by decide)).2
        ⟨Nat.prime_two.prime.squarefree, (show Nat.Prime 1201 by norm_num).prime.squarefree⟩
    have hd : z * z ∣ 2402 := ⟨_, by simpa [pow_two] using hz.symm⟩
    have hu := hs z hd
    have he : z = 1 := Nat.isUnit_iff.mp hu
    simpa [he] using hz

theorem example_weight_sq : W 7 1 ^ 2 = 4237128 := by
  rw [W, example_values.1, example_values.2, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num

theorem example_exception : Allowed 7 1 ∧ W 7 1 < (7 : ℝ) ^ (4 - (1 : ℝ)/16) := by
  constructor
  · norm_num [Allowed, Nat.Coprime, Nat.gcd, Nat.odd_iff]
  · apply lt_of_pow_lt_pow_left₀ 16 (by positivity)
    rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul, example_weight_sq]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 7)]
    norm_num

end WeightedABC

#print axioms WeightedABC.example_exception
