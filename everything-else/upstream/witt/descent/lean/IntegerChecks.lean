import IntegerTable

/-!
# Exact verification of the ten initial tables

All decisions use kernel reduction.
-/

namespace ABCHeight.Descent.Check

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem prescribed_79_table : passes ⟨12, 4, 4, 79, 1500⟩ 91571200 20000000 106 758350000 := by
  decide +kernel

theorem prescribed_101_table : passes ⟨12, 4, 4, 101, 1500⟩ 91571200 20000000 106 757870000 := by
  decide +kernel

theorem counting_43_table : passes ⟨3, 2, 2, 43, 375⟩ 29868600 20000000 58 189270000 := by
  decide +kernel

theorem counting_101_table : passes ⟨3, 2, 2, 101, 375⟩ 29868600 20000000 58 188440000 := by
  decide +kernel

theorem square_prescribed_table : passes ⟨12, 4, 4, 3, 1800⟩ 148726100 0 6 377960000 := by
  decide +kernel

theorem square_counting_table : passes ⟨3, 2, 2, 3, 450⟩ 44153100 0 6 99450000 := by
  decide +kernel

theorem quartic_prescribed_table : passes ⟨12, 4, 8, 3, 1800⟩ 119456100 0 12 482040000 := by
  decide +kernel

theorem quartic_counting_table : passes ⟨3, 2, 4, 3, 450⟩ 36603300 0 12 131890000 := by
  decide +kernel

theorem cubic_prescribed_table : passes ⟨12, 4, 4, 7, 1500⟩ 118663300 0 12 425720000 := by
  decide +kernel

theorem cubic_counting_table : passes ⟨3, 2, 2, 7, 375⟩ 36206900 0 12 115480000 := by
  decide +kernel

end ABCHeight.Descent.Check
