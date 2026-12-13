import ABCChecked
import Confirmed
import FundingFloor
import QuadraticEnvelope
import RefinedSearch
import RefinedKernel

/-!
The stronger endpoint checks, alongside the original direct transfer.
The implementation imports the OpenAI theorem files. The parameter
changes used for the sharper estimates live in separate namespaces.
-/
#print axioms ABCHeight.feasible_iff
#print axioms ABCHeight.benchmark_sharp
#print axioms ABCHeight.benchmark_minimal
#print axioms ABCHeight.benchmark_bound
#print axioms ABCHeight.sharp_scale
#print axioms ABCHeight.inverted
#print axioms ABCHeight.Digits.feasible_iff
#print axioms ABCHeight.Digits.floor_minimum
#print axioms ABCHeight.Digits.floor_cost
#print axioms ABCHeight.Envelope.lower
#print axioms ABCHeight.Envelope.sharp
#print axioms ABCHeight.Envelope.coefficient_bounds
#print axioms ABCHeight.Envelope.standard_floor
#print axioms OAI.NumberTheory.ABC.DigitTransport.target_floor
#print axioms OAI.NumberTheory.ABC.Count.Sharp.calls
#print axioms ABCHeight.Sharp.signedLine
#print axioms ABCHeight.Sharp.weighted_radical
#print axioms ABCHeight.Sharp.general_unconditional
#print axioms ABCHeight.Sharp.smooth_sixteenth_unconditional
#print axioms ABCHeight.Powers.mass_of_powers
#print axioms ABCHeight.Powers.two_powers
#print axioms ABCHeight.Refined.main
#print axioms ABCHeight.Refined.smooth
#print axioms ABCHeight.Refined.weighted
#print axioms ABCHeight.Refined.mordell_40
#print axioms ABCHeight.Refined.mordell_57
#print axioms ABCHeight.Refined.benchmark
#print axioms ABCHeight.Refined.divisor_40
#print axioms ABCHeight.Refined.divisor_57
#print axioms ABCHeight.Refined.kernel_40
#print axioms ABCHeight.Refined.kernel_57
#print axioms ABCHeight.Refined.kernel_threshold
#print axioms ABCHeight.Refined.quartic_594
#print axioms ABCHeight.Refined.quartic_region
#print axioms ABCHeight.Refined.quartic_exact
#print axioms ABCHeight.Refined.benchmark_exact
#print axioms ABCHeight.Refined.integer_defect
#print axioms ABCHeight.Refined.smooth_defect
#print axioms ABCHeight.Refined.quartic_defect
