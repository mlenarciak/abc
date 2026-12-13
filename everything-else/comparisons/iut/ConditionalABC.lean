import Iut.MainTheorem

/-! The dependency of both classical formulations on the project’s open
Corollary 3.12 variant, checked against the pinned public proof. -/

namespace Iut.ProofWork

theorem conditionalIntegerABC (h : Cor312VariantHolds) : ClassicalABCInt :=
  classicalABCInt_of_nat (classicalABC_of_variant h)

#check Iut.classicalABC_of_variant
#print axioms Iut.classicalABC_of_variant
#print axioms conditionalIntegerABC

end Iut.ProofWork
