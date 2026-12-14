import PositiveParts

/-!
# Polygonal charge at midpoints and left endpoints

The points start at a positive fraction `f`. The two grids use
`δ = 0` for midpoints and `δ = 1` for left endpoints.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent

def grid (R f δ : ℝ) (i : ℕ) : ℝ := f + (2*i+1-δ)/R

theorem grid_sum {R δ : ℝ} (hR : 0 < R) (hδ : δ = 0 ∨ δ = 1)
    (u f : ℝ) (a : ℕ) :
    (∑ i ∈ range a, part (u - grid R f δ i)) ≤
      R * ((u-f)^2/4) + δ * part (u-f) := by
  apply le_of_mul_le_mul_left _ hR
  rw [mul_sum]
  have hw (i : ℕ) : R * part (u - grid R f δ i) =
      part (R*(u-f)-2*i-1+δ) := by
    rw [← part_mul hR.le]
    congr 1
    unfold grid
    field_simp
    ring
  simp_rw [hw]
  rcases hδ with h | h
  · simp only [h, add_zero, zero_mul]
    exact (cells (R*(u-f)) a).trans (le_of_eq (by ring))
  simp only [h, sub_add_cancel, one_mul]
  have hi := cells_left (R*(u-f)) a
  rw [part_mul hR.le] at hi
  exact hi.trans (le_of_eq (by ring))

variable {ι : Type*}

def polygon (s : Finset ι) (c u : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ s, c j * part (u j - t)

def area (s : Finset ι) (c u : ι → ℝ) (f : ℝ) : ℝ :=
  ∑ j ∈ s, c j * ((u j-f)^2/4)

theorem polygon_sum {R δ : ℝ} (hR : 0 < R) (hδ : δ = 0 ∨ δ = 1)
    {s : Finset ι} {c : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (u : ι → ℝ) (f : ℝ) (a : ℕ) :
    (∑ i ∈ range a, polygon s c u (grid R f δ i)) ≤
      R * area s c u f + δ * polygon s c u f := by
  unfold polygon area
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun j hj => ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (grid_sum hR hδ (u j) f a) (hc j hj)).trans
    (le_of_eq (by ring))

end ABCHeight.Descent
