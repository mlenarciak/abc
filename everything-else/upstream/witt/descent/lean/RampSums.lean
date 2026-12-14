import IntegerTable
import PositiveParts

/-!
# Exact positive-part sums for the low ranks

Clipping the number of terms matters at odd ranks. Both bounds
in the minimum defining `ramp` are used.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

theorem affine_sum (R j t : ℝ) (n : ℕ) (ht : t = n) :
    (∑ i ∈ range n, (R - 2*j*((i:ℝ)+1))) = t*R - j*t*(t+1) := by
  subst t
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem ramp_sum (r j : ℕ) (hj : 0 < j) :
    (∑ i ∈ range (r/2), part ((r:ℝ)+2 - 2*j*((i:ℝ)+1))) = (ramp r j : ℝ) := by
  let t := min (r/2) ((r+2)/(2*j))
  have ht : t ≤ r/2 := min_le_left _ _
  have hp : 0 < 2*j := by omega
  have hc : t * (2*j) ≤ r+2 := (Nat.le_div_iff_mul_le hp).mp (min_le_right _ _)
  have he (i : ℕ) (hl : i ∈ range (r/2)) (hn : i ∉ range t) :
      part ((r:ℝ)+2 - 2*j*((i:ℝ)+1)) = 0 := by
    have hu : i < r/2 := mem_range.mp hl
    have hv : t ≤ i := le_of_not_gt (mt mem_range.mpr hn)
    have hw : (r+2)/(2*j) < i+1 := by unfold t at hv; omega
    have ha := (Nat.div_lt_iff_lt_mul hp).mp hw
    have hb : (r:ℝ)+2 < (i+1:ℝ)*(2*j) := by exact_mod_cast ha
    exact max_eq_left (by linarith)
  rw [← sum_subset (range_mono ht) he]
  have hi : j*(t+1) ≤ r+2 ∨ t = 0 := by
    rcases Nat.eq_zero_or_pos t with hz | ht'
    · exact Or.inr hz
    left
    calc
      _ ≤ j*(t+t) := Nat.mul_le_mul_left _ (by omega)
      _ = t*(2*j) := by ring
      _ ≤ r+2 := hc
  have hh : j*t*(t+1) ≤ t*(r+2) := by
    rcases hi with h | h
    · rw [show j*t*(t+1) = t*(j*(t+1)) by ring]
      exact Nat.mul_le_mul_left _ h
    simp [h]
  change _ = ((t*(r+2)-j*t*(t+1):ℕ):ℝ)
  rw [Nat.cast_sub hh]
  push_cast
  rw [← affine_sum _ _ _ t rfl]
  refine le_antisymm ?_ ?_
  · apply sum_le_sum
    intro i hi
    have hu := le_trans (Nat.mul_le_mul_right (2*j)
      (show i+1 ≤ t from mem_range.mp hi)) hc
    have hv : (i+1:ℝ)*(2*j) ≤ r+2 := by exact_mod_cast hu
    exact max_le (by linarith) le_rfl
  · exact sum_le_sum (fun i _ => le_max_right _ _)

end ABCHeight.Descent.Check
