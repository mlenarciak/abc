import Mathlib

namespace CountExample

/-- At each weight cutoff there are only sqrt(T) positive indices. -/
theorem square_sublevel (T n : ℕ) : n^2 ≤ T ↔ n ≤ Nat.sqrt T :=
  Nat.le_sqrt'.symm

/-- Take the formal height and weight both equal to n². At epsilon two,
    arbitrarily large indices violate every proposed height constant. -/
theorem sparse_weights_allow_unbounded_ratios (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ C * ((n:ℝ)^2) < ((n:ℝ)^2)^2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max C 1) (N:ℝ))
  have hN : (N:ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn1 : (1:ℝ) < n := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hn
  have hc : C < n := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hn
  refine ⟨n, by exact_mod_cast hN, ?_⟩
  have hsq : C < (n:ℝ)^2 := lt_of_lt_of_le hc (by nlinarith [sq_nonneg ((n:ℝ)-1)])
  simpa only [pow_two ((n:ℝ)^2)] using
    (mul_lt_mul_of_pos_right hsq (by positivity : 0 < (n:ℝ)^2))

end CountExample
