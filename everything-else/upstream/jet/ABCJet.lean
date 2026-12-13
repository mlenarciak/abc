import ABCTuned
import JetCommon

/-!
Numerical and arithmetic thresholds for all signed sums, the associated
finite search for optimal multipliers, and sharp comparisons of indices.
-/

#print axioms ABCHeight.Direct.positive
#print axioms ABCHeight.Direct.signed
#print axioms ABCHeight.Direct.signed_power
#print axioms ABCHeight.Direct.signed_uniform
#print axioms ABCHeight.Direct.power_bound
#print axioms ABCHeight.Direct.finite_moving
#print axioms ABCHeight.Direct.benchmark_kernel
#print axioms ABCHeight.Asym.divisor_38
#print axioms ABCHeight.Digits.logarithmic_cost
#print axioms ABCHeight.Shift.delayed_master
#print axioms ABCHeight.Shift.delayed_below
#print axioms ABCHeight.Shift.eighth_35
#print axioms ABCHeight.Shift.sixteenth_60
#print axioms ABCHeight.Shift.quartic_474
#print axioms ABCHeight.Joint.delayed
#print axioms ABCHeight.Joint.delayed_11
#print axioms ABCHeight.Joint.delayed_16
#print axioms ABCHeight.Joint.delayed_64
#print axioms ABCHeight.Joint.delayed_128
#print axioms ABCHeight.Joint.quartic_455
#print axioms ABCHeight.Joint.delayed_gt_39
#print axioms ABCHeight.Joint.delayed_gt_57
#print axioms ABCHeight.Joint.delayed_gt_227
#print axioms ABCHeight.Joint.delayed_gt_454
#print axioms ABCHeight.Joint.every_defect
#print axioms ABCHeight.Joint.mem_maximizers
#print axioms ABCHeight.Joint.bestPower_spec
#print axioms ABCHeight.Digits.tuned_range
#print axioms ABCHeight.Shift.tuned_master
#print axioms ABCHeight.Shift.tuned_below
#print axioms ABCHeight.Shift.from_tuned
#print axioms ABCHeight.Joint.every_jet_defect
#print axioms ABCHeight.Joint.every_jet_index
#print axioms ABCHeight.Joint.jet_limits
#print axioms ABCHeight.Joint.jet_budget
#print axioms ABCHeight.Joint.improved_tuned
#print axioms ABCHeight.Joint.jet_11
#print axioms ABCHeight.Joint.jet_128
#print axioms ABCHeight.Joint.jet_16
#print axioms ABCHeight.Joint.jet_64
#print axioms ABCHeight.Joint.jet_main
#print axioms ABCHeight.Joint.jet_tower
#print axioms ABCHeight.Joint.quartic_402
#print axioms ABCHeight.Joint.quartic_402_odd
#print axioms ABCHeight.Joint.jet_gt_37
#print axioms ABCHeight.Joint.jet_gt_52
#print axioms ABCHeight.Joint.jet_gt_202
#print axioms ABCHeight.Joint.jet_gt_401
#print axioms ABCHeight.Jet.bits_spec
#print axioms ABCHeight.Jet.index_ok
#print axioms ABCHeight.Jet.shifted
#print axioms ABCHeight.Jet.positive
#print axioms ABCHeight.Jet.signed
#print axioms ABCHeight.Jet.signed_power
#print axioms ABCHeight.Jet.signed_uniform
#print axioms ABCHeight.Jet.signed_strict
#print axioms ABCHeight.Jet.signed_tenths
#print axioms ABCHeight.Jet.score_le
#print axioms ABCHeight.Jet.affine_comparison
#print axioms ABCHeight.Jet.global_comparison
#print axioms ABCHeight.Jet.sharp_floor
#print axioms ABCHeight.Jet.sharp_comparison
#print axioms ABCHeight.Jet.ratio_strict
#print axioms ABCHeight.Jet.localize
#print axioms ABCHeight.Jet.greatest
#print axioms ABCHeight.Jet.comparison
#print axioms ABCHeight.Jet.search_ok
#print axioms ABCHeight.Jet.compare_search
#print axioms ABCHeight.Jet.sharp_search
#print axioms ABCHeight.Jet.mem_maximizers
#print axioms ABCHeight.Jet.bestPower_spec
#print axioms ABCHeight.Jet.signed_above
#print axioms ABCHeight.Jet.signed_search
