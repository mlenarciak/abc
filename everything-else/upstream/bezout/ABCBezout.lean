import BezoutExamples
import PatchCommon

/-!
The multiplicative Bézout correction, its cost in the tower scale, and
its consequences for signed abc and the exact optimal multiplier.
-/

#print axioms ABCHeight.Certified.improved_bezout
#print axioms ABCHeight.Digits.bezout_range
#print axioms ABCHeight.Digits.feasible_iff
#print axioms ABCHeight.Digits.logarithmic_cost
#print axioms ABCHeight.Joint.improved_bezout
#print axioms ABCHeight.Shift.Setup.bezout_labels
#print axioms ABCHeight.Shift.from_bezout
#print axioms ABCHeight.Units.certify
#print axioms ABCHeight.Units.deg_residual_cheaper
#print axioms ABCHeight.Units.extract
#print axioms ABCHeight.Units.jet_substitute
#print axioms ABCHeight.Units.jets
#print axioms OAI.NumberTheory.ABC.DigitTransport.Cost.TiltRate.budget
#print axioms OAI.NumberTheory.ABC.DigitTransport.Fold.expand
#print axioms OAI.NumberTheory.ABC.Transport.Delayed.delayed_schedule
#print axioms ABCHeight.Mixed.Row.large_potentials
#print axioms ABCHeight.Mixed.linear_large
#print axioms ABCHeight.Mixed.shared_input
#print axioms ABCHeight.Mixed.shared_polar
#print axioms ABCHeight.Shift.bezout_master
#print axioms ABCHeight.Shift.bezout_below
#print axioms ABCHeight.Joint.every_bezout_defect
#print axioms ABCHeight.Joint.bezout_10
#print axioms ABCHeight.Joint.bezout_gt_16
#print axioms ABCHeight.Joint.bezout_cost_17
#print axioms ABCHeight.Joint.bezout_11
#print axioms ABCHeight.Joint.bezout_gt_18
#print axioms ABCHeight.Joint.bezout_cost_19
#print axioms ABCHeight.Joint.bezout_16
#print axioms ABCHeight.Joint.bezout_gt_25
#print axioms ABCHeight.Joint.bezout_cost_26
#print axioms ABCHeight.Joint.bezout_64
#print axioms ABCHeight.Joint.bezout_gt_93
#print axioms ABCHeight.Joint.bezout_cost_94
#print axioms ABCHeight.Joint.bezout_101
#print axioms ABCHeight.Joint.bezout_gt_145
#print axioms ABCHeight.Joint.bezout_cost_146
#print axioms ABCHeight.Joint.bezout_128
#print axioms ABCHeight.Joint.bezout_gt_183
#print axioms ABCHeight.Joint.bezout_cost_184
#print axioms ABCHeight.Joint.quartic_184_odd
#print axioms ABCHeight.Joint.quartic_184
#print axioms ABCHeight.Patch.index_ok
#print axioms ABCHeight.Patch.shifted
#print axioms ABCHeight.Patch.signed_uniform
#print axioms ABCHeight.Patch.signed_strict
#print axioms ABCHeight.Patch.signed_power
#print axioms ABCHeight.Patch.signed_tenths
#print axioms ABCHeight.Patch.positive
#print axioms ABCHeight.Patch.signed
#print axioms ABCHeight.Patch.affine_comparison
#print axioms ABCHeight.Patch.global_comparison
#print axioms ABCHeight.Patch.sharp_floor
#print axioms ABCHeight.Patch.sharp_comparison
#print axioms ABCHeight.Patch.ratio_strict
#print axioms ABCHeight.Patch.localize
#print axioms ABCHeight.Patch.greatest
#print axioms ABCHeight.Patch.comparison
#print axioms ABCHeight.Patch.search_ok
#print axioms ABCHeight.Patch.compare_search
#print axioms ABCHeight.Patch.sharp_search
#print axioms ABCHeight.Patch.mem_maximizers
#print axioms ABCHeight.Patch.bestPower_spec
#print axioms ABCHeight.Patch.signed_above
#print axioms ABCHeight.Patch.signed_search
