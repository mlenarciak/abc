import ClippedLabels

/-!
# Changing the degree scale

Normalize after selecting the labels and summing the order inequalities.
Both the leading weight and the ordinary degree are divided by the same
positive real factor.
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

def bills (v : Profile) (k r : ℕ) (h : ℝ) (i : ℕ) := total v k (cap r h i)

def shares (r : ℕ) (h : ℝ) (i : ℕ) := share (cap r h i)

variable {F : Type*} [Field F] {N k r : ℕ} {v : Profile} {τ h : ℝ}
    {s : Finset F} {D : F → ℝ} {ℓ : ℕ → F}

theorem Labels.list (hl : Labels v k N τ s D ℓ)
    (hh : 0 ≤ h) (hr : (r:ℝ)+2 ≤ N*(2+h)) (i : ℕ) :
    LabelMixture s D (cap r h i) (τ * bills v k r h i) (shares r h i) := by
  obtain ⟨ht, hu, hn⟩ := cap_range hh hl.size hr i
  exact hl.mixture ht hu hn

theorem Labels.normalize (hl : Labels v k N τ s D ℓ)
    (hh : 0 ≤ h) (hr : (r:ℝ)+2 ≤ N*(2+h)) {L M : ℝ}
    (hs : L ≤ h*M + running (fun i => τ * bills v k r h i) (r/2) +
      D 0 * multiplier r h (shares r h) (r/2)) :
    Aggregate r h (v.twiceOrigin/2) (r/2) (bills v k r h) (shares r h) (L/τ) (M/τ) := by
  refine ⟨fun i _ => (hl.list hh hr i).unit, ?_⟩
  have hp := hl.scale
  rw [hl.origin.2, running, ← mul_sum] at hs
  unfold running
  field_simp
  linarith only [hs]

theorem reduce_tail {k l : ℕ} (ht : 1 ≤ (3*(k:ℝ)+4)*h) (hp : 0 ≤ h) :
    tailCost h l ≤ tailCost h k := by
  rcases le_total l k with hl | hl
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => le_max_left _ _)
  refine le_of_eq (sum_subset (range_mono hl) ?_).symm
  intro i _ hk
  have he : (k:ℝ) ≤ i := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hk))
  exact max_eq_left (by linarith only [ht, mul_le_mul_of_nonneg_right he hp])

theorem cap_zero (r i : ℕ) : cap r 0 i = min 1 (pos r i) := by
  rw [cap, pos, add_zero, show 2*(i:ℝ)+2 = 2*(i+1:ℝ) by ring]

theorem first_share (r : ℕ) :
    shares r 0 0 = min 1 (4*r/(3*(r+2:ℝ))) := by
  have he : pos r 0 = 2/((r:ℝ)+2) := by norm_num [pos]
  rw [shares, cap_zero, he, min_eq_right ((div_le_one (by positivity)).mpr (by simp)), share]
  congr 1
  field_simp
  ring

end ABCHeight.Descent.Check
