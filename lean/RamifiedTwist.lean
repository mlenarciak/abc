import BenchmarkDescent

/-! Normalized degree and exponent arithmetic for the quadratic twist at the moving type III primes. -/

namespace RamifiedTwist

/-- Equal squared Petersson norms and the exact period-area change. -/
theorem normalized_degree {P area d : ℝ} (hd : d ≠ 0) (ha : area ≠ 0) :
    P/(area/d) = d*(P/area) := by
  field_simp

/-- At the two rational Mordell levels, the amount by which a degree upper
exponent exceeds the height slope differs by exactly one half. -/
theorem mordell_threshold (θ : ℝ) :
    θ-7/4 < 1/3 ↔ θ < 25/12 := by constructor <;> intro h <;> linarith

/-- X is log x and L is log d. The two choices of k are 5/2 and 7/2.
E absorbs the logarithmic and edge-of-strip errors. -/
theorem rational_frey_budget {X L k θ E C : ℝ}
    (lower : X+k*L ≤ 2*θ*L+E) (exceptional : 2*L ≤ X+C) :
    (2+k-2*θ)*L ≤ E+C := by linarith only [lower, exceptional]

theorem frey_thresholds (θ : ℝ) :
    (0 < 2+5/2-2*θ ↔ θ < 9/4) ∧
    (0 < 2+7/2-2*θ ↔ θ < 11/4) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem exponent_two {X L E : ℝ} (bound : X+(7/2)*L ≤ 4*L+E) :
    2*X ≤ L+2*E := by linarith

/-- An exceptional prime and an upper height budget bound log D with the strict
11/4 threshold. The budget includes any analytic errors in E. -/
theorem numericExceptional {x p D Y : ℕ} (hx : 0 < x) (hDpos : 0 < D)
    (hp : p.Prime) (hs : Squarefree D) (kernel : 169*x^2+1=D*Y^2)
    (divides : p^2 ∣ 169*x^2+1) (large : x^3 ≤ p^4)
    {θ E : ℝ} (strict : θ < 11/4)
    (budget : Real.log x + (7/2)*Real.log D ≤ 2*θ*Real.log D + E) :
    Real.log D ≤ (E + 2*Real.log 170)/(11/2-2*θ) := by
  have hn := BenchmarkDescent.exceptional_prime_bounds_kernel hx hp hs kernel divides large
  have h : (D:ℝ)^2 ≤ (170:ℝ)^2*(x:ℝ) := by exact_mod_cast hn
  have hD : 0 < (D:ℝ) := by exact_mod_cast hDpos
  have hX : 0 < (x:ℝ) := by exact_mod_cast hx
  have hh := Real.log_le_log (by positivity : 0 < (D:ℝ)^2) h
  rw [Real.log_mul (by positivity) hX.ne', Real.log_pow, Real.log_pow] at hh
  apply (le_div_iff₀ (by linarith : 0 < 11/2-2*θ)).mpr
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith only [hh,budget]

end RamifiedTwist

#print axioms RamifiedTwist.numericExceptional
#print axioms RamifiedTwist.normalized_degree
#print axioms RamifiedTwist.mordell_threshold
#print axioms RamifiedTwist.rational_frey_budget
#print axioms RamifiedTwist.frey_thresholds
#print axioms RamifiedTwist.exponent_two
