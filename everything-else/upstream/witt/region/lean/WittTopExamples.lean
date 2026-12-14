import WittTopMinimum

/-! # Exact endpoints beyond the shifted arithmetic calculation -/

namespace ABCHeight.WittArc

open Spine
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] [Infinite k] {m : ℕ}

theorem obstruction_two [CharP k 2] :
    RegionPoint k 2 9 1 0 592 m ↔ 5104 ≤ m := by
  have H : Threshold 2 9 39 := by unfold Threshold; decide
  rw [minimum_iff (by decide) (by decide) (by decide) (by decide) H]
  exact Iff.rfl

local instance primeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem obstruction_thirteen [CharP k 13] :
    RegionPoint k 13 4 1 0 36335 m ↔ 142298 ≤ m := by
  have H : Threshold 13 4 565 := by unfold Threshold; decide
  rw [minimum_iff (by decide) (by decide) (by decide) (by decide) H]
  exact Iff.rfl

theorem obstruction_three [CharP k 3] :
    RegionPoint k 3 8 1 0 7614 m ↔ 58806 ≤ m := by
  have H : Threshold 3 8 323 := by unfold Threshold; decide
  rw [minimum_iff (by decide) (by decide) (by decide) (by decide) H]
  exact Iff.rfl

end ABCHeight.WittArc
