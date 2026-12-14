import RankSchedule

/-!
# Eight grids and ten sets of theorem parameters
-/

namespace ABCHeight.Descent.Check

theorem prescribed_79_plan :
    Plan ⟨12, 4, 4, 79, 1500⟩ 35 108 106 (1/108) 0 (8.661451) (2*8.661451) (3/2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, prescribed_79_cost⟩ <;> norm_num

theorem prescribed_101_plan :
    Plan ⟨12, 4, 4, 101, 1500⟩ 35 108 106 (1/108) 0 (8.661451) (2*8.661451) (3/2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, prescribed_101_cost⟩ <;> norm_num

theorem counting_43_plan :
    Plan ⟨3, 2, 2, 43, 375⟩ 19 60 58 (1/60) 0 (2.727001) (2*2.727001) (3/8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, counting_43_cost⟩ <;> norm_num

theorem counting_101_plan :
    Plan ⟨3, 2, 2, 101, 375⟩ 19 60 58 (1/60) 0 (2.727001) (2*2.727001) (3/8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, counting_101_cost⟩ <;> norm_num

theorem square_prescribed_plan :
    Plan ⟨12, 4, 4, 3, 1800⟩ 0 4 6 (1/4) 1 (45/8) (2*(45/8)+12) (3/2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, square_prescribed_cost⟩ <;> norm_num

theorem square_counting_plan :
    Plan ⟨3, 2, 2, 3, 450⟩ 0 4 6 (1/4) 1 (27/16) (2*(27/16)+9/2) (3/8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, square_counting_cost⟩ <;> norm_num

theorem quartic_prescribed_plan :
    Plan ⟨12, 4, 8, 3, 1800⟩ 1 7 12 (1/7) 1 (657/98) (2*(657/98)+114/7) (3/2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, quartic_prescribed_cost⟩ <;> norm_num

theorem quartic_counting_plan :
    Plan ⟨3, 2, 4, 3, 450⟩ 1 7 12 (1/7) 1 (405/196) (2*(405/196)+93/14) (3/8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, quartic_counting_cost⟩ <;> norm_num

theorem cubic_prescribed_plan :
    Plan ⟨12, 4, 4, 7, 1500⟩ 1 7 12 (1/7) 1 (1305/196) (2*(1305/196)+102/7) (3/2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cubic_prescribed_cost⟩ <;> norm_num

theorem cubic_counting_plan :
    Plan ⟨3, 2, 2, 7, 375⟩ 1 7 12 (1/7) 1 (801/392) (2*(801/392)+81/14) (3/8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cubic_counting_cost⟩ <;> norm_num

end ABCHeight.Descent.Check
