import ABCChecked
import DigitBarriers
import PriceFloor
import FundingFloor
import ShiftDefect
import ShiftPowerKernel
import ShiftFullSearch

/-!
The compact schedule, shifted probe and asymmetric count.
Compile in the compact graph using the pinned digit source variant.
-/
#print axioms OAI.NumberTheory.ABC.DigitTransport.target_floor
#print axioms ABCHeight.Digits.feasible_iff
#print axioms ABCHeight.Digits.cost_lower
#print axioms ABCHeight.Digits.cost_upper
#print axioms ABCHeight.Barriers.fixed_height
#print axioms ABCHeight.Barriers.variable_height
#print axioms ABCHeight.Barriers.channel_bound
#print axioms ABCHeight.Barriers.polynomial_cap
#print axioms ABCHeight.PriceFloor.Prices.packet_floor
#print axioms ABCHeight.PriceFloor.Prices.logarithmic_floor
#print axioms ABCHeight.Shift.affine_unconditional
#print axioms ABCHeight.Shift.general_unconditional
#print axioms ABCHeight.Shift.main
#print axioms ABCHeight.Shift.feasible_iff
#print axioms ABCHeight.Shift.optimized
#print axioms ABCHeight.Shift.eighth_optimal
#print axioms ABCHeight.Shift.sixteenth_optimal
#print axioms ABCHeight.Shift.sixtyfourth_optimal
#print axioms ABCHeight.Shift.quartic_optimal
#print axioms ABCHeight.Shift.eighth_38
#print axioms ABCHeight.Shift.sixteenth_66
#print axioms ABCHeight.Shift.quartic_all_532
#print axioms ABCHeight.Shift.quartic_decomposition
#print axioms ABCHeight.Shift.power_kernel
#print axioms ABCHeight.Shift.square_divisor
#print axioms ABCHeight.Shift.univariate_266
#print axioms ABCHeight.Shift.integer_defect
#print axioms ABCHeight.Shift.quartic_defect
#print axioms ABCHeight.Shift.full_region
#print axioms ABCHeight.Shift.no_equality
#print axioms ABCHeight.Shift.full_exact
#print axioms ABCHeight.Shift.quartic_exact
#print axioms ABCHeight.Shift.benchmark_exact
#print axioms ABCHeight.Asym.count_input
#print axioms ABCHeight.Asym.line_input
#print axioms ABCHeight.Asym.cert_input
#print axioms ABCHeight.Asym.certificate
#print axioms ABCHeight.Asym.sum_bound
#print axioms ABCHeight.Asym.successor_bound
#print axioms ABCHeight.Asym.defect
#print axioms ABCHeight.Asym.smooth_at
#print axioms ABCHeight.Asym.smooth_defect
#print axioms ABCHeight.Asym.square_tower
#print axioms ABCHeight.Asym.benchmark
#print axioms ABCHeight.Asym.divisor_38
#print axioms ABCHeight.Asym.kernel_38
#print axioms ABCHeight.Asym.kernel_threshold
