import OAIClassicalBridge
import OAIHeightBridge
import BenchmarkKernelEffective
import BenchmarkSearch
import WeightedSearch
import WeightedEndpoint
import WeightedEffective
import WeightedExample

/-!
Direct applications of the two published OpenAI theorems to our definitions.
In particular, no corollary from the separate IUT route is assumed.
-/
namespace CheckedABC

open TwoNorms.Benchmark
open WeightedABC

theorem pointwise : WeightedABC.Pointwise :=
  WeightedABC.classicalABC_iff_pointwise.mp PrimeFactorABC.positive

theorem quartic : WeightedABC.FiniteExceptions :=
  WeightedABC.integerABC_iff_finite.mp PrimeFactorABC.signed

theorem weighted_region {ε : ℝ} (hε : 0 < ε) {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r : ℝ) ^ (4 - ε)) :
    r^8 < 3 ^ tower (parameter ε) :=
  explicit_exception effective_bound hε hrs hex

theorem benchmark_row {j p : ℕ}
    (hs : p^2 ∣ 169 * (29^(227 + 256*j))^2 + 1)
    (hl : (29^(227 + 256*j))^3 ≤ p^4) :
    6 * (227 + 256*j) < tower 170667 :=
  index_bound (b := 227+256*j) (h := p) ⟨hs, hl⟩

theorem large_kernel {b D Y : ℕ} (h : 169*(29^b)^2+1 = D*Y^2)
    (hb : tower 170667 ≤ 6*b) :
    170^2 * 29^b < D^2 :=
  kernel_threshold effective_bound h hb

theorem finite_progression :
    {j : ℕ | ∃ p : ℕ, p.Prime ∧ p^2 ∣ 169 * (29^(227+256*j))^2 + 1 ∧
      (29^(227+256*j))^3 ≤ p^4}.Finite := by
  apply (Set.finite_Iio (tower 170667)).subset
  rintro j ⟨p, _, hs, hl⟩
  have H := benchmark_row (j := j) (p := p) hs hl
  change j < tower 170667
  omega

theorem exact_quartic_search {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (r s : ℕ) : (r, s) ∈ allExceptions p q ↔
      Allowed r s ∧ W r s < (r : ℝ) ^ (4 - (p : ℝ) / q) :=
  search_exact effective_bound hp hq r s

theorem exact_benchmark_search (j p : ℕ) :
    (j,p) ∈ completeSearch (tower 170667) ↔
      p.Prime ∧ p^2 ∣ 169 * (29^(227+256*j))^2 + 1 ∧ (29^(227+256*j))^3 ≤ p^4 :=
  completeSearch_spec effective_bound j p

#print axioms exact_quartic_search
#print axioms exact_benchmark_search
#print axioms large_kernel
#print axioms finite_progression
#print axioms OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
#print axioms OAI.NumberTheory.ABC.Effective.log_radical_bound
#print axioms PrimeFactorABC.positive
#print axioms PrimeFactorABC.signed
#print axioms PrimeFactorABC.finite_benchmark
#print axioms TwoNorms.Benchmark.index_bound
#print axioms TwoNorms.Benchmark.effective_finite
#print axioms WeightedABC.example_exception
#print axioms pointwise
#print axioms quartic
#print axioms weighted_region
#print axioms benchmark_row

end CheckedABC
