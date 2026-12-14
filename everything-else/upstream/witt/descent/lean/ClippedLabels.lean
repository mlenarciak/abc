import LabelMixtures
import DiagonalCaps

/-!
# Interpolation up to the transverse endpoint
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

def share (t : ℝ) := min 1 (4*(1-t)/3)

def total (v : Profile) (k : ℕ) (t : ℝ) :=
  v.twiceOrigin/2 * share t + reduced v k t

variable {F : Type*} [Field F] {N k : ℕ} {v : Profile} {τ t : ℝ}
    {s : Finset F} {D : F → ℝ} {ℓ : ℕ → F}

theorem reduced_large (v : Profile) (k : ℕ) (hl : 1/4 ≤ t) (hu : t ≤ 1) :
    reduced v k t = 2*v.g*(1-t) := by
  have he : tailCost t k = 0 := by
    refine sum_eq_zero (fun j _ => ?_)
    have hx : 0 ≤ (j:ℝ) * t := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact max_eq_left (by linarith only [hx, hl])
  rw [reduced, he, mul_zero, add_zero, part, max_eq_right (by linarith)]

theorem Labels.mixture (h : Labels v k N τ s D ℓ)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hn : 1 ≤ N*t) :
    LabelMixture s D t (τ*total v k t) (share t) := by
  rcases le_or_gt t (1/4) with he | he
  · have hs : share t = 1 := min_eq_left (by linarith)
    rw [total, hs, mul_one]
    exact h.early ht hu hn
  have hs : share t = 4*(1-t)/3 := min_eq_right (by linarith)
  have hc : (4:ℝ) ≤ N := by exact_mod_cast h.size
  have ha := h.early (t := 1/4) (by norm_num) (by norm_num) (by linarith)
  have hb : LabelMixture s D 1 0 0 := LabelMixture.transverse
  have hm := LabelMixture.mix ha hb (t := share t)
    (by rw [hs]; linarith) (min_le_left _ _)
  have hw : share t*(1/4)+(1-share t)*1 = t := by rw [hs]; ring
  have hv : share t * (τ*(v.twiceOrigin/2 + reduced v k (1/4))) +
      (1-share t)*0 = τ * total v k t := by
    rw [total, hs, reduced_large _ _ le_rfl (by norm_num), reduced_large _ _ he.le hu]
    ring
  rwa [hw, hv, mul_zero, mul_one, add_zero] at hm

theorem cap_range {r : ℕ} {a : ℝ} (ha : 0 ≤ a) (hs : 4 ≤ N)
    (hh : (r:ℝ)+2 ≤ N*(2+a)) (i : ℕ) :
    0 ≤ cap r a i ∧ cap r a i ≤ 1 ∧ 1 ≤ N * cap r a i := by
  have hm : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold cap
  refine ⟨le_min zero_le_one (by positivity), min_le_left _ _, ?_⟩
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (N:ℝ)), mul_one, ← mul_div_assoc]
  refine le_min hm ((le_div_iff₀ (by positivity)).mpr ?_)
  linarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) i)]

end ABCHeight.Descent.Check
