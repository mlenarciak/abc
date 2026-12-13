module

public import QuadRate
import QuadCount
import QuadRestore
import QuadCert

/-!
Two repeated-prime layers and distinct input and output energies at linear Witt length.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC Real ABC.Rational

theorem certificate [WeakSide] : CertInput := cert_input (line_input count_input)

theorem any_side {m : ℕ} (t : Triple) (i : Fin 3) (hm : 10^16 ≤ m)
    (hH : exp (exp (145*10^30*(m:ℝ)^54)) ≤ t.H) :
    (if i=0 then recovery (1/(m:ℝ))/2*(t.H-log t.a) else 0) +
      (log (t.val i)-log (radical (t.val i)))/(13*ratio (order m)) +
      second (t.val i)/32 <
      1/2*log (radical (other t i)) + 12*t.H/(m:ℝ) := by
  let _ : WeakSide := ⟨i⟩
  exact at_height certificate t hm hH

#print axioms certificate
#print axioms any_side

end ABCHeight.Quad
