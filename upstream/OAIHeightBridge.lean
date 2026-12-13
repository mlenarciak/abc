import BenchmarkEffective
import OAI.NumberTheory.ABC.Effective.Main

/-!
For use with the OpenAI project pinned at 0a7d702ba75db81ba09de7600adeefcd637588c1.
An explicit bound for every benchmark row, with the height tower kept symbolic.
-/
namespace TwoNorms.Benchmark

theorem effective_bound : LogRadicalBound :=
  OAI.NumberTheory.ABC.Effective.log_radical_bound

theorem index_bound {b h : ℕ} (hh : Hits b h) : 6 * b < tower 170667 :=
  index_of_log_radical effective_bound hh

theorem effective_finite : {b : ℕ | ∃ d, Hits b d}.Finite :=
  finite_of_log_radical effective_bound

#print axioms index_bound
#print axioms effective_finite

end TwoNorms.Benchmark
