import JointThreshold
import OAI.NumberTheory.ABC.Effective.Statement

/-! A real defect and an explicit uniform height index. -/

namespace ABCHeight.Joint

open ABCHeight.Shift
open OAI.NumberTheory.ABC
open Real TwoNorms.Benchmark Digits

noncomputable def index (η : ℝ) : ℕ := max 38 ⌈3.988764/η - 0.22655⌉₊

noncomputable def oldIndex (η : ℝ) : ℕ := ⌈64000 / η⌉₊

theorem upstream_id (η : ℝ) :
    tower (oldIndex η) = Effective.heightThreshold η := rfl

theorem index_floor (η : ℝ) : 38 ≤ index η := le_max_left ..

theorem index_le {η : ℝ} (hη : 0 < η) {m : ℕ} :
    index η ≤ m ↔ 38 ≤ m ∧ 3.988764 ≤ η * (m + 0.22655) := by
  rw [index,max_le_iff,Nat.ceil_le,sub_le_iff_le_add,div_le_iff₀ hη,mul_comm η]

/-- At every tower from 38 on, one inequality fixes the defect. -/
theorem every_index_sharp {m : ℕ} (hm : 38 ≤ m) {η : ℝ} (hη : 0 < η)
    (h : 3.988764 ≤ η*(m+0.226554))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) := by
  let t := (50*m*log 2 - 73.51)/54
  have hm' : (38:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) m)
  have ht : 23.026 ≤ t := by unfold t; linarith only [hm',h₀]
  have hs : cost (master t) ≤ (tower m:ℝ) := by
    apply master_fits (by linarith only [ht]) (by omega)
    rw [max_eq_right (by linarith only [ht] : (23026:ℝ)/1000 ≤ t)]
    unfold t
    linarith
  apply main (by linarith only [ht] : 23 ≤ t) hη _ ha hb hadd cop (hs.trans hH)
  have hx : 2.56*(m+0.226554) ≤ 3.988764*(t+1.5067) := by
    unfold t
    linarith only [hm',h₀]
  linarith only [h,mul_le_mul_of_nonneg_left hx hη.le]

/-- At every tower from 38 on, one inequality fixes the defect. -/
theorem every_index {m : ℕ} (hm : 38 ≤ m) {η : ℝ} (hη : 0 < η)
    (h : 3.988764 ≤ η*(m+0.22655))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) :=
  every_index_sharp hm hη (by linarith only [h,hη]) ha hb hadd cop hH

/-- The uniform estimate includes all real positive defects. -/
theorem every_defect (η : ℝ) (hη : 0 < η)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower (index η):ℝ) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) :=
  every_index (index_floor η) hη ((index_le hη).mp le_rfl).2 ha hb hadd cop hH

theorem index_upper {η : ℝ} (_hη : 0 < η) (hm : 38 < index η) :
    (index η:ℝ) < 3.988764/η + 0.77345 := by
  have hm' : 38 < ⌈3.988764/η-0.22655⌉₊ := by unfold index at hm;omega
  have ht : 0 < 3.988764/η-0.22655 := Nat.ceil_pos.mp (by omega)
  rw [index,max_eq_right hm'.le]
  linarith only [Nat.ceil_lt_add_one ht.le]

/-- The ratio estimate is uniform away from the floor. -/
theorem comparison {η : ℝ} (hη : 0 < η) (hm : 38 < index η) :
    15726 * index η < oldIndex η ∧ 16045 * index η < oldIndex η + 12411 := by
  have hm' : (39:ℝ) ≤ index η := by exact_mod_cast (show 39 ≤ index η by omega)
  have hh : 16045 * ((index η:ℝ)-0.77345) < oldIndex η := by
    have hu := index_upper hη hm
    have hv : 16045 * (3.988764/η) < 64000/η := by
      rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hη]
      norm_num
    unfold oldIndex
    linarith only [hu,hv,Nat.le_ceil (64000/η)]
  constructor
  · exact_mod_cast (show (15726:ℝ) * index η < oldIndex η by linarith only [hh,hm'])
  · exact_mod_cast (show (16045:ℝ) * index η < oldIndex η + 12411 by linarith only [hh])

theorem global_comparison {η : ℝ} (hη : 0 < η) (hhalf : η < 1/2) :
    3368 * index η < oldIndex η := by
  by_cases hm : 38 < index η
  · have hh := (comparison hη hm).1
    omega
  have h : (128000:ℝ) < oldIndex η := by
    unfold oldIndex
    exact lt_of_lt_of_le ((lt_div_iff₀ hη).mpr (by linarith only [hhalf])) (Nat.le_ceil _)
  have : 128000 < oldIndex η := by exact_mod_cast h
  omega

theorem leading {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 0.1) :
    3.988764 - 0.22655*η ≤ η * index η ∧ η * index η < 3.988764 + 0.77345*η := by
  have hh := ((index_le hη).mp (le_refl (index η))).2
  have hm : 38 < index η := by
    by_contra! h
    have hm' : (index η:ℝ) ≤ 38 := by exact_mod_cast h
    linarith only [hh,hsmall,mul_le_mul_of_nonneg_left hm' hη.le]
  have hu := index_upper hη hm
  exact ⟨by linarith only [hh],by linarith only [(lt_div_iff₀ hη).mp (show (index η:ℝ) - 0.77345 < 3.988764/η by linarith only [hu])]⟩

#print axioms every_index
#print axioms every_defect
#print axioms global_comparison
#print axioms comparison
#print axioms leading

end ABCHeight.Joint
