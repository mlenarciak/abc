import NormalizedPrices

/-!
# Low and high rank estimates with the actual label schedule
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

variable {i k r base : ℕ} {v : Profile} {h L M f δ D B : ℝ}

theorem bill_small (hi : i < r/2) :
    bills v k r 0 i - v.twiceOrigin/2 * shares r 0 i ≤ reduced v (r/6) (pos r i) := by
  have hh : 2*(i:ℝ)+2 ≤ r := by exact_mod_cast (show 2*i+2 ≤ r by omega)
  have he : pos r i ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp : 0 ≤ pos r i := by unfold pos; positivity
  have hb : (r:ℝ) ≤ 6*((r/6 : ℕ):ℝ)+6 := by exact_mod_cast (show r ≤ 6*(r/6)+6 by omega)
  have hc : 1 ≤ (3*((r/6:ℕ):ℝ)+4)*pos r i := by
    unfold pos
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hb, Nat.cast_nonneg (α := ℝ) i,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (r/6)) (Nat.cast_nonneg (α := ℝ) i)]
  rw [bills, shares, total, cap_zero, min_eq_right he, add_sub_cancel_left, reduced, reduced]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (reduce_tail hc hp) (by positivity))

theorem short_ranks (hr : 2 ≤ r)
    (q : Aggregate r 0 (v.twiceOrigin/2) (r/2) (bills v k r 0) (shares r 0) L M) :
    L ≤ (numerator v r:ℝ) / (6*((r:ℝ)+2)) :=
  low_bound hr q (first_share r).le (fun _ hi => bill_small hi)

theorem bill_grid (hh : h = (r+2)*f - 1 - δ) (i : ℕ) :
    bills v k r h i - v.twiceOrigin/2 * shares r h i =
      polygon (range (k+1)) (charge v) node (grid (r+2) f δ i) := by
  have he : cap r h i = min 1 (grid (r+2) f δ i) := by
    rw [cap, grid, hh]
    congr 1
    field_simp
    ring
  rw [bills, shares, total, add_sub_cancel_left, he, ← reduced_eq]
  let t := grid (r+2) f δ i
  have hv (x : ℝ) (hx : 1 ≤ x) : polygon (range (k+1)) (charge v) node x = 0 := by
    apply sum_eq_zero
    intro j _
    have hj : node j ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    rw [part, max_eq_left (by linarith : node j-x ≤ 0), mul_zero]
  rcases le_total t 1 with ht | ht
  · rw [min_eq_right ht]
  rw [min_eq_left ht, hv 1 le_rfl, hv _ ht]

end ABCHeight.Descent.Check
