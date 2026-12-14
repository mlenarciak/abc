import WittSpineFinal

/-! # Exact frontier certificates at small primes -/

namespace ABCHeight.WittArc
open Spine
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem certificate_2_4 : Threshold 2 4 2 ∧
    ∀ d, d+1 ≤ 4-1 → ∃ X, PlaceCheck 2 4 2 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 2 := by omega
  interval_cases d
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨2,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_2_5 : Threshold 2 5 3 ∧
    ∀ d, d+1 ≤ 5-1 → ∃ X, PlaceCheck 2 5 3 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 3 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨2,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_2_6 : Threshold 2 6 7 ∧
    ∀ d, d+1 ≤ 6-1 → ∃ X, PlaceCheck 2 6 7 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 4 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨2,by unfold PlaceCheck; decide⟩
  · exact ⟨4,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_2_7 : Threshold 2 7 14 ∧
    ∀ d, d+1 ≤ 7-1 → ∃ X, PlaceCheck 2 7 14 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 5 := by omega
  interval_cases d
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨2,by unfold PlaceCheck; decide⟩
  · exact ⟨4,by unfold PlaceCheck; decide⟩
  · exact ⟨8,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_2_8 : Threshold 2 8 23 ∧
    ∀ d, d+1 ≤ 8-1 → ∃ X, PlaceCheck 2 8 23 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 6 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨2,by unfold PlaceCheck; decide⟩
  · exact ⟨4,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨8,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_2_10 : Threshold 2 10 63 ∧
    ∀ d, d+1 ≤ 10-1 → ∃ X, PlaceCheck 2 10 63 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 8 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨2,by unfold PlaceCheck; decide⟩
  · exact ⟨4,by unfold PlaceCheck; decide⟩
  · exact ⟨8,by unfold PlaceCheck; decide⟩
  · exact ⟨16,by unfold PlaceCheck; decide⟩
  · exact ⟨32,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_3_5 : Threshold 3 5 20 ∧
    ∀ d, d+1 ≤ 5-1 → ∃ X, PlaceCheck 3 5 20 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 3 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩
  · exact ⟨6,by unfold PlaceCheck; decide⟩
  · exact ⟨0,by unfold PlaceCheck; decide⟩

theorem certificate_5_4 : Threshold 5 4 34 ∧
    ∀ d, d+1 ≤ 4-1 → ∃ X, PlaceCheck 5 4 34 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 2 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨5,by unfold PlaceCheck; decide⟩
  · exact ⟨15,by unfold PlaceCheck; decide⟩

theorem certificate_7_5 : Threshold 7 5 524 ∧
    ∀ d, d+1 ≤ 5-1 → ∃ X, PlaceCheck 7 5 524 d X := by
  constructor
  · unfold Threshold; decide
  intro d hd
  have he : d ≤ 3 := by omega
  interval_cases d
  · exact ⟨1,by unfold PlaceCheck; decide⟩
  · exact ⟨7,by unfold PlaceCheck; decide⟩
  · exact ⟨49,by unfold PlaceCheck; decide⟩
  · exact ⟨245,by unfold PlaceCheck; decide⟩

end ABCHeight.WittArc
