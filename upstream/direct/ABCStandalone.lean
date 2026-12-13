import IntegerPowers
import AsymBenchmark

/-!
Theorems without a hypothesis of classical abc, effective abc, or IUT.
This derivation uses the underlying machinery of OpenAI's proof, including
the adelic comparison and polynomial certificates, with revised parameters.
-/
namespace ABCHeight.Direct
open TwoNorms.Benchmark

theorem finite_moving :
    {b : ℕ | ∃ h : ℕ, h^2 ∣ 169 * (29^b)^2 + 1 ∧ (29^b)^3 ≤ h^4}.Finite := by
  apply (Set.finite_Iio (tower 38)).subset
  rintro b ⟨h,hh,hl⟩
  have := Asym.benchmark (b:=b) (h:=h) ⟨hh,hl⟩
  change b < tower 38
  omega

theorem benchmark_kernel {b D Y : ℕ} (he : 169*(29^b)^2+1 = D*Y^2)
    (hb : tower 38 ≤ 6*b) :
    (169*(29^b)^2+1)^222 < D^223 ∧ 170^2*29^b < D^2 :=
  ⟨Asym.kernel_38 he hb,Asym.kernel_threshold he hb⟩

#print axioms positive
#print axioms signed
#print axioms signed_power
#print axioms signed_uniform
#print axioms power_bound
#print axioms finite_moving
#print axioms benchmark_kernel
#print axioms Asym.divisor_38

end ABCHeight.Direct
