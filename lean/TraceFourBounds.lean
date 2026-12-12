import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Numerical transfers for the four-ideal clipped-grid argument.
The first result encodes the two finite grid dimensions. None of these
lemmas asserts the interpolation rank or the analytic height bounds.
-/

namespace TraceFourBounds

/-- The layer coefficient [z^d](1 + ... + z^20)^4 in the range d ≤ 39. -/
def layer (d : ℕ) : ℕ :=
  (d+1)*(d+2)*(d+3)/6 - 4*((d-20)*(d-19)*(d-18)/6)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem dimension_sums :
    layer 39 = 6160 ∧
    (∑ i ∈ Finset.range 8, (layer 39 - layer (39-2*i))) = 10080 ∧
    (∑ i ∈ Finset.Icc (8:ℕ) 19, layer (39-2*i)) = 9420 := by
  decide +kernel

theorem slice_decomposition {q t b : ℕ} (hq : 4 ≤ q)
    (hb : b ≤ 4*(q-1)) (h : q*t+b = 40*q-1) :
    (t=37 ∧ b=3*q-1) ∨ (t=38 ∧ b=2*q-1) ∨ (t=39 ∧ b=q-1) := by
  have he : q*t+b+1 = 40*q := by omega
  have h1 : t ≤ 39 := by
    by_contra! hbad
    nlinarith
  have h2 : 37 ≤ t := by
    by_contra! hbad
    have hb2 : b+4 ≤ 4*q := by omega
    have ht2 : t ≤ 36 := by omega
    nlinarith
  interval_cases t <;> omega

theorem finite_grid_width {u δ : ℝ} (hu : 0 < u) (hδ : δ < 2/7) :
    2*8*u + 4*21*δ*u < 40*u := by nlinarith

theorem rough_dyadic {x y w : ℝ} (h1 : w ≤ 3*x/2) (h2 : w ≤ x/2+17*y/21) :
    w ≤ 51*(x+y)/76 := by linarith

theorem intermediate_range {x y w : ℝ} (ha : 8*y/7 ≤ x)
    (h : w ≤ x/2+6*y/7) : w ≤ 2*(x+y)/3 := by linarith

theorem real_character {x y w : ℝ} (h1 : w ≤ 3*x/2)
    (h2 : w ≤ x/2+5*y/7) : w ≤ 5*(x+y)/8 := by linarith

noncomputable def cutoff : ℝ := 8 * Real.exp (1/2) / 7
noncomputable def exponent : ℝ := 1/2+1/(2*(1+cutoff))

theorem cutoff_bounds : 15/8 < cutoff ∧ cutoff < 19/10 := by
  have hs : (Real.exp (1/2))^2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hp : 0 < Real.exp (1/2) := Real.exp_pos _
  unfold cutoff
  constructor
  · nlinarith [Real.exp_one_gt_d9]
  · nlinarith [Real.exp_one_lt_d9]

theorem exponent_bounds : 51/76 < exponent ∧ exponent < 31/46 := by
  obtain ⟨hl,hu⟩ := cutoff_bounds
  have hp : 0 < 2*(1+cutoff) := by linarith
  unfold exponent
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    linarith

theorem large_discriminant {x y w : ℝ} (ha : cutoff*y ≤ x)
    (h : w ≤ x/2+y) : w ≤ exponent*(x+y) := by
  have hp : 0 < 2*(1+cutoff) := by linarith [cutoff_bounds.1]
  calc
    _ ≤ x/2+y := h
    _ ≤ exponent*(x+y) := by
      unfold exponent
      rw [add_mul, show 1/(2*(1+cutoff)) * (x+y) = (x+y)/(2*(1+cutoff)) by ring,
        ← sub_le_iff_le_add', le_div_iff₀ hp]
      nlinarith

end TraceFourBounds
