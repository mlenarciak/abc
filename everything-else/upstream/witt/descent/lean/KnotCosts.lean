import LowBound
import GridBound

/-!
# Polygon data for blocks of three equal labels

The first coefficient is twice the second-order cost per unit exponent.
The remaining coefficients encode the changes of cost.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

def charge (v : Profile) (k : ℕ) : ℝ :=
  if k = 0 then 2*v.g else v.jump*(3*(k:ℝ)+1)

def node (k : ℕ) : ℝ := 1/(3*(k:ℝ)+1)

theorem charge_nonneg (v : Profile) (i : ℕ) : 0 ≤ charge v i := by
  unfold charge
  split <;> positivity

def knotCost (v : Profile) (K : ℕ) (f : ℝ) :=
  linearCost ((v.twiceOrigin:ℝ)/2) f (range (K+1)) (charge v) node

def labelCost (v : Profile) (K : ℕ) (f : ℝ) :=
  (v.twiceOrigin:ℝ)/2 + polygon (range (K+1)) (charge v) node f

def TopCost (v : Profile) (K : ℕ) (f δ D B : ℝ) : Prop :=
  knotCost v K f ≤ D ∧ 2*D + δ * labelCost v K f ≤ B

set_option maxHeartbeats 6000000 in
theorem prescribed_79_cost :
    TopCost ⟨12, 4, 4, 79, 1500⟩ 35 (1/108) 0 (8.661451) (2*8.661451) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num

set_option maxHeartbeats 6000000 in
theorem prescribed_101_cost :
    TopCost ⟨12, 4, 4, 101, 1500⟩ 35 (1/108) 0 (8.661451) (2*8.661451) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num

set_option maxHeartbeats 6000000 in
theorem counting_43_cost :
    TopCost ⟨3, 2, 2, 43, 375⟩ 19 (1/60) 0 (2.727001) (2*2.727001) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num

set_option maxHeartbeats 6000000 in
theorem counting_101_cost :
    TopCost ⟨3, 2, 2, 101, 375⟩ 19 (1/60) 0 (2.727001) (2*2.727001) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num

set_option maxHeartbeats 6000000 in
theorem square_prescribed_cost :
    TopCost ⟨12, 4, 4, 3, 1800⟩ 0 (1/4) 1 (45/8) (2*(45/8)+12) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num [labelCost, polygon, charge, node, part, Finset.sum_range_succ, max_def]

set_option maxHeartbeats 6000000 in
theorem square_counting_cost :
    TopCost ⟨3, 2, 2, 3, 450⟩ 0 (1/4) 1 (27/16) (2*(27/16)+9/2) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num [labelCost, polygon, charge, node, part, Finset.sum_range_succ, max_def]

set_option maxHeartbeats 6000000 in
theorem quartic_prescribed_cost :
    TopCost ⟨12, 4, 8, 3, 1800⟩ 1 (1/7) 1 (657/98) (2*(657/98)+114/7) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num [labelCost, polygon, charge, node, part, Finset.sum_range_succ, max_def]

set_option maxHeartbeats 6000000 in
theorem quartic_counting_cost :
    TopCost ⟨3, 2, 4, 3, 450⟩ 1 (1/7) 1 (405/196) (2*(405/196)+93/14) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num [labelCost, polygon, charge, node, part, Finset.sum_range_succ, max_def]

set_option maxHeartbeats 6000000 in
theorem cubic_prescribed_cost :
    TopCost ⟨12, 4, 4, 7, 1500⟩ 1 (1/7) 1 (1305/196) (2*(1305/196)+102/7) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num [labelCost, polygon, charge, node, part, Finset.sum_range_succ, max_def]

set_option maxHeartbeats 6000000 in
theorem cubic_counting_cost :
    TopCost ⟨3, 2, 2, 7, 375⟩ 1 (1/7) 1 (801/392) (2*(801/392)+81/14) := by
  constructor
  · norm_num [knotCost, linearCost, area, charge, node, Finset.sum_range_succ]
  · norm_num [labelCost, polygon, charge, node, part, Finset.sum_range_succ, max_def]

end ABCHeight.Descent.Check
