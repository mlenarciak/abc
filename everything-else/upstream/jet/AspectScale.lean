module

public import MaskBudget
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Preserve the actual logarithm in the packet aspect bound. The max
allows tests and gap to retain their definitions at all natural inputs.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.DigitTransport

def packetScale (s : ℝ) := max 1 (250000000 * Real.log s)

lemma packetScale_one (s : ℝ) : 1 ≤ packetScale s := le_max_left ..

lemma packetScale_pos (s : ℝ) : 0 < packetScale s :=
  zero_lt_one.trans_le (packetScale_one s)

lemma packetScale_le {s : ℝ} (hs : 10^10 ≤ s) : packetScale s ≤ s :=
  max_le (by linarith only [hs]) (by linarith only [packet_log hs])

lemma packetScale_budget (s : ℝ) :
    10 * Real.log s ≤ packetScale s / 25000000 := by
  linarith only [show 250000000 * Real.log s ≤ packetScale s from le_max_right ..]

lemma packetScale_eq {s : ℝ} (hs : 10^10 ≤ s) : packetScale s = 250000000 * Real.log s := by
  have hh := Real.log_le_log (by norm_num) (show (2:ℝ) ≤ s by linarith only [hs])
  exact max_eq_right (by linarith only [hh,Real.log_two_gt_d9])

#print axioms packetScale_eq
end OAI.NumberTheory.ABC.DigitTransport
