module

public import AsymRate
import AsymCount
import AsymRestore
import AsymCert

/-!
For two summands of small radical, the loss decays as a power of
the third iterated logarithm of c. OpenAI's construction supplies
the one-target argument. Its directional data are reworked here.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational

theorem certificate : CertInput := cert_input (line_input count_input)

theorem sum_bound {a b c m : ℕ} (ha : 0 < a) (hab : a ≤ b) (he : a + b = c)
    (hc : Nat.Coprime a b) (hm : 100000 ≤ m)
    (hH : exp (exp (145*10^30*(m:ℝ)^108)) ≤ log c) :
    log c < log (radical c) + 32*log (radical (a*b)) +
      (225*log c + 65*log a)/(m:ℝ) :=
  at_height certificate ⟨a,b,c,ha,hab,he,hc⟩ hm hH

theorem successor_bound {b m : ℕ} (hb : 1 ≤ b) (hm : 100000 ≤ m)
    (hH : exp (exp (145*10^30*(m:ℝ)^108)) ≤ log (1+b:ℕ)) :
    log (1+b:ℕ) < log (radical (1+b)) + 32*log (radical b) +
      (225*log (1+b:ℕ))/(m:ℝ) :=
  one_at_height certificate hb hm hH

#print axioms certificate
#print axioms sum_bound
#print axioms successor_bound

end ABCHeight.Asym
