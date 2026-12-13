import BenchmarkTransfer
import OAI.NumberTheory.ABC.Main

/-!
For use with the OpenAI project pinned at 0a7d702ba75db81ba09de7600adeefcd637588c1.
This imports the Lean theorem implementation directly.
-/
namespace PrimeFactorABC

theorem uniform : Uniform := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

theorem positive : Iut.ClassicalABC := classicalABC uniform

theorem signed : Iut.ClassicalABCInt := classicalABCInt uniform

open TwoNorms.Benchmark in
theorem finite_benchmark : {b : ℕ | ∃ d, Hits b d}.Finite :=
  finite_of_uniform uniform

#print axioms positive
#print axioms signed
#print axioms finite_benchmark

end PrimeFactorABC
