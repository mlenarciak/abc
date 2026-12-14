import WittLayers

/-! # The initial coefficient on the projective curve -/

noncomputable section

namespace ABCHeight.WittArc

/-- Select the terms attaining index D at x-degree i. -/
def initial {k : Type*} [Field k] (p D i : ℕ) (f : MP k) : MP k :=
  selectTerms f (f.support.filter fun e => Index p i e = D)

/-- The special fiber of the reciprocal chart after Teichmüller scaling. -/
def profileFun {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (P : MP k) (R : WittVector p k) (z : k) : k :=
  MvPolynomial.eval
    (WittVector.frobenius (B (WittVector.frobenius (WittVector.teichmuller p z * R)))).coeff P

end ABCHeight.WittArc
