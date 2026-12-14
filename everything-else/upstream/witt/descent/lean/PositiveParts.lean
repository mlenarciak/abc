import SummingOrders

/-!
# Summing a polygon on equally spaced points

For a single positive part, one cell is bounded by a difference of squares.
Summing does not require analytic integration or rounding the breakpoint.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent

def part (x : ℝ) : ℝ := max 0 x

theorem part_cell (x : ℝ) :
    4 * part (x-1) ≤ part x ^ 2 - part (x-2) ^ 2 := by
  unfold part
  rcases le_or_gt x 0 with h | h
  · rw [max_eq_left h, max_eq_left (show x-1 ≤ 0 by linarith),
      max_eq_left (show x-2 ≤ 0 by linarith)]
    norm_num
  rw [max_eq_right h.le]
  rcases le_or_gt x 1 with h' | h'
  · rw [max_eq_left (show x-1 ≤ 0 by linarith), max_eq_left (show x-2 ≤ 0 by linarith)]
    nlinarith only [sq_nonneg x]
  rw [max_eq_right (show 0 ≤ x-1 by linarith)]
  rcases le_or_gt x 2 with h'' | h''
  · rw [max_eq_left (show x-2 ≤ 0 by linarith)]
    nlinarith only [sq_nonneg (x-2)]
  rw [max_eq_right (show 0 ≤ x-2 by linarith)]
  linarith

theorem cells (q : ℝ) (a : ℕ) :
    (∑ i ∈ range a, part (q-2*i-1)) ≤ q^2/4 := by
  let V (i : ℕ) := part (q - 2*i)^2
  have hh (i : ℕ) : 4 * part (q-2*i-1) ≤ V i - V (i+1) := by
    unfold V
    rw [Nat.cast_succ, show q-2*((i:ℝ)+1) = q-2*i-2 by ring]
    exact part_cell _
  have hs : 4 * (∑ i ∈ range a, part (q-2*i-1)) ≤ V 0 - V a := by
    rw [mul_sum, ← sum_range_sub' V a]
    exact sum_le_sum (fun i _ => hh i)
  have hc : V 0 ≤ q^2 := by
    simp only [V, part, Nat.cast_zero, mul_zero, sub_zero]
    rcases le_total q 0 with h | h
    · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg q
    · rw [max_eq_right h]
  linarith only [hs, hc, show 0 ≤ V a from sq_nonneg _]

theorem cells_left (q : ℝ) (a : ℕ) :
    (∑ i ∈ range a, part (q-2*i)) ≤ q^2/4 + part q := by
  cases a with
  | zero =>
    simp only [range_zero, sum_empty]
    exact add_nonneg (by positivity) (le_max_left _ _)
  | succ a =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, sub_zero]
    refine add_le_add (le_trans ?_ (cells q a)) le_rfl
    refine sum_le_sum (fun i _ => ?_)
    unfold part
    rw [Nat.cast_succ]
    exact max_le_max le_rfl (by linarith)

theorem part_mul {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    part (r*x) = r * part x := by
  unfold part
  rw [mul_max_of_nonneg _ _ hr, mul_zero]

end ABCHeight.Descent
