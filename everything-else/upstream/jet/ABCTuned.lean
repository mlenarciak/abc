import ABCStandalone
import JointDelayed
import JointSearch
import TunedExamples
import TunedUniform

/-!
The base proof and its signed extension, with delayed translation, variable
jet radius and a clipped count. Lower comparisons refer to the displayed
choice of parameters at the indicated threshold.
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
