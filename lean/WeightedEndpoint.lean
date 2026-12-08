import WeightedForward
import WeightedReverse
import WeightedReverseHeight
import WeightedFinite
import WeightedCountingGap

namespace WeightedABC

theorem to_abc : Pointwise → Iut.ClassicalABC :=
  abc_of_charts (fun _ _ _ => chart_bound)

theorem classicalABC_iff_pointwise : Iut.ClassicalABC ↔ Pointwise :=
  ⟨of_abc, to_abc⟩

theorem classicalABC_iff_finite : Iut.ClassicalABC ↔ FiniteExceptions :=
  classicalABC_iff_pointwise.trans pointwise_iff_finite

theorem integerABC_iff_finite : Iut.ClassicalABCInt ↔ FiniteExceptions :=
  Iut.classicalABC_iff_int.symm.trans classicalABC_iff_finite

end WeightedABC

#print axioms WeightedABC.of_abc
#print axioms WeightedABC.chart_bound
#print axioms WeightedABC.to_abc
#print axioms WeightedABC.classicalABC_iff_pointwise
#print axioms WeightedABC.pointwise_iff_finite
#print axioms WeightedABC.classicalABC_iff_finite
#print axioms WeightedABC.integerABC_iff_finite
#print axioms CountExample.square_sublevel
#print axioms CountExample.sparse_weights_allow_unbounded_ratios
