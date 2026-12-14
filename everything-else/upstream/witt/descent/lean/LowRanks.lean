import RampSums

/-!
# The cost of the low-rank descent

A label after the initial three changes the cost by a positive part.
The number of such terms is bounded by the current rank divided by six.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

def tailCost (t : ℝ) (k : ℕ) :=
  ∑ j ∈ range k, part (1 - (3*((j:ℝ)+1)+1)*t)

def reduced (v : Profile) (k : ℕ) (t : ℝ) :=
  2*v.g*part (1-t) + v.jump*tailCost t k

def pos (r i : ℕ) : ℝ := 2*((i:ℝ)+1)/((r:ℝ)+2)

theorem one_sum (r j : ℕ) (hj : 0 < j) :
    ((r:ℝ)+2) * (∑ i ∈ range (r/2), part (1 - j*pos r i)) = ramp r j := by
  rw [← ramp_sum r j hj, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← part_mul (by positivity : 0 ≤ (r:ℝ)+2)]
  congr 1
  unfold pos
  field_simp

theorem tails_sum (r k : ℕ) :
    ((r:ℝ)+2) * (∑ i ∈ range (r/2), tailCost (pos r i) k) = ramps r k := by
  induction k with
  | zero => simp [ramps, tailCost]
  | succ k ih =>
    have hh (i : ℕ) : tailCost (pos r i) (k+1) =
        tailCost (pos r i) k + part (1-((3*(k+1)+1:ℕ):ℝ)*pos r i) := by
      unfold tailCost
      rw [sum_range_succ]
      push_cast
      rfl
    simp_rw [hh]
    rw [sum_add_distrib, mul_add, ih, one_sum r _ (by omega), ramps, Nat.cast_add]

theorem reduced_sum (v : Profile) (r k : ℕ) :
    ((r:ℝ)+2) * (∑ i ∈ range (r/2), reduced v k (pos r i)) =
    2*v.g*(ramp r 1:ℝ) + v.jump*(ramps r k:ℝ) := by
  have hh := one_sum r 1 (by decide)
  simp only [Nat.cast_one, one_mul] at hh
  unfold reduced
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, mul_add, mul_left_comm ((r:ℝ)+2) (2*v.g),
    mul_left_comm ((r:ℝ)+2) (v.jump:ℝ), hh, tails_sum]

theorem simple_cost (v : Profile) (r : ℕ) :
    v.twiceOrigin / 2 * ((r:ℝ) + min 1 (4*r/(3*(r+2:ℝ)))) +
      (∑ i ∈ range (r/2), reduced v (r/6) (pos r i)) =
    (numerator v r:ℝ) / (6*((r:ℝ)+2)) := by
  have hx : (0:ℝ) < 3*(r+2:ℝ) := by positivity
  have hh : min 1 (4*r/(3*(r+2:ℝ))) * (3*(r+2:ℝ)) = min (3*(r+2:ℝ)) (4*r) := by
    rw [min_mul_of_nonneg _ _ hx.le, one_mul, div_mul_cancel₀ _ hx.ne']
  have hs := reduced_sum v r (r/6)
  unfold numerator
  dsimp only
  push_cast
  apply (eq_div_iff (by positivity)).mpr
  linarith only [hs, congrArg (fun x : ℝ => (v.twiceOrigin:ℝ)*x) hh]

end ABCHeight.Descent.Check
