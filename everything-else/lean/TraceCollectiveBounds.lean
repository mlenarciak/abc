import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Numerical transfers for the many-direction clipped-grid argument.
These statements check arithmetic implications of the height estimates.
They do not formalize interpolation, matching or the character-sum input.
-/

namespace TraceCollectiveBounds

noncomputable def rootE : ℝ := Real.exp (1/2)
noncomputable def cutoff : ℝ := 2 * rootE
noncomputable def gain : ℝ := 1/6 - 1/(8*rootE)
noncomputable def exponent : ℝ := 1/2 + (1/2-gain)/(1+cutoff)

theorem rootE_bounds : (16487:ℝ)/10000 < rootE ∧ rootE < 16488/10000 := by
  have hs : rootE^2 = Real.exp 1 := by
    unfold rootE
    rw [sq, ← Real.exp_add]
    norm_num
  have hp : 0 < rootE := Real.exp_pos _
  constructor
  · nlinarith [Real.exp_one_gt_d9]
  · nlinarith [Real.exp_one_lt_d9]

theorem gain_bounds : (908:ℝ)/10000 < gain ∧ gain < 909/10000 := by
  obtain ⟨hl,hu⟩ := rootE_bounds
  have hp : 0 < 8 * rootE := by linarith
  unfold gain
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ hp]
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ hp]
    linarith

theorem exponent_bounds : (595:ℝ)/1000 < exponent ∧ exponent < 596/1000 := by
  obtain ⟨hl,hu⟩ := rootE_bounds
  obtain ⟨gl,gu⟩ := gain_bounds
  unfold exponent cutoff
  have hp : 0 < 1 + 2 * rootE := by linarith
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    linarith

theorem small_discriminant {x y w : ℝ} (h1 : w ≤ 3*x/2)
    (h2 : w ≤ x/2+5*y/8) : w ≤ 15*(x+y)/26 := by linarith

theorem medium_discriminant {x y w : ℝ} (h1 : y ≤ x)
    (h2 : w ≤ x/2+2*y/3) : w ≤ 7*(x+y)/12 := by linarith

theorem upper_medium_discriminant {x y w : ℝ} (h1 : 2*y ≤ x)
    (h2 : w ≤ x/2+3*y/4) : w ≤ 7*(x+y)/12 := by linarith

theorem real_character {x y w : ℝ} (h : w ≤ x/2+y/2) :
    w ≤ (x+y)/2 := by linarith

theorem large_discriminant {x y w : ℝ} (ha : cutoff*y ≤ x)
    (h : w ≤ x/2+(1-gain)*y) : w ≤ exponent*(x+y) := by
  have hp : 0 < 1+cutoff := by unfold cutoff; linarith [rootE_bounds.1]
  have hg : 0 < 1/2-gain := by linarith [gain_bounds.2]
  have hprod := mul_le_mul_of_nonneg_left ha hg.le
  calc
    _ ≤ x/2+(1-gain)*y := h
    _ ≤ exponent*(x+y) := by
      unfold exponent
      rw [add_mul, div_mul_eq_mul_div (1/2-gain) (1+cutoff), ← sub_le_iff_le_add', le_div_iff₀ hp]
      linarith

theorem simpler_three_fifths {x y w : ℝ} (hy : 0 ≤ y)
    (ha : cutoff*y ≤ x) (h : w ≤ x/2+11*y/12) : w ≤ 3*(x+y)/5 := by
  have hc : 19/6 ≤ cutoff := by unfold cutoff; linarith [rootE_bounds.1]
  linarith [mul_le_mul_of_nonneg_right hc hy]

theorem quadratic_cost {u ξ : ℝ} (hu : 0 < u) (hξ : ξ < 1/12) :
    ξ*u < (u/6)/2 := by nlinarith

theorem cubic_cost {u δ : ℝ} (hu : 0 < u) (hδ : δ < 1/2) :
    δ*u/3 < (u/3)/2 ∧ 2*δ*u/3 < u/3 := by
  constructor <;> nlinarith

end TraceCollectiveBounds
