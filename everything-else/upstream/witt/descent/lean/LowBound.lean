import LowRanks
import GridBound

/-!
# Applying the low-rank formulas to the diagonal recurrence

The identity at the first weight suffices. Every later weight has
already been subtracted in the reduced cost.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

variable {v : Profile} {r : ℕ} {Z w : ℕ → ℝ} {L M : ℝ}

theorem first_branch (hr : 2 ≤ r)
    (q : Aggregate r 0 ((v.twiceOrigin:ℝ)/2) (r/2) Z w L M) :
    multiplier r 0 w (r/2) = r - running w (r/2) + w 0 := by
  have hw : running w (r/2) ≤ ((r/2:ℕ):ℝ) := by
    refine le_trans (b := ∑ _i ∈ range (r/2), (1:ℝ))
      (sum_le_sum (fun j hj => (q.weights j (mem_range.mp hj)).2)) ?_
    simp
  have ht : ((r/2:ℕ):ℝ)+1 ≤ r := by exact_mod_cast (show r/2+1 ≤ r by omega)
  have he : running w 1 = w 0 := by simp [running]
  have hp := (q.weights 0 (by omega)).1
  unfold multiplier
  rw [he, max_eq_right (by linarith)]
  ring

theorem low_bound (hr : 2 ≤ r)
    (q : Aggregate r 0 ((v.twiceOrigin:ℝ)/2) (r/2) Z w L M)
    (hw : w 0 ≤ min 1 (4*r/(3*(r+2:ℝ))))
    (hz : ∀ i < r/2, Z i - v.twiceOrigin/2*w i ≤ reduced v (r/6) (pos r i)) :
    L ≤ (numerator v r:ℝ) / (6*((r:ℝ)+2)) := by
  have hs : running Z (r/2) - v.twiceOrigin/2 * running w (r/2) ≤
      ∑ i ∈ range (r/2), reduced v (r/6) (pos r i) := by
    unfold running
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum (fun i hi => hz i (mem_range.mp hi))
  have hq := q.sum
  rw [first_branch hr q] at hq
  rw [← simple_cost]
  linarith only [hs, hq,
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (v.twiceOrigin:ℝ)/2)]

end ABCHeight.Descent.Check
