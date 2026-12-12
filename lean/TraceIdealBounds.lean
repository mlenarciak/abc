import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Finite comparisons for the short-ideal trace bound.
These results use the height inequalities as hypotheses. They do not
formalize the character-sum, determinant, or class matching arguments.
-/

namespace TraceIdealBounds

theorem finite_grid_margin {k δ : ℝ} (hk : 4 ≤ k)
    (hδ : δ ≤ 1 / 4 - 1 / k) :
    let ξ := 1 / (100*k)
    let J := 10*k
    let width := 1 + (J+1)/2 + 2*ξ*(J+1)
    2*δ*(1+1/J) + width/(J*(1-ξ)) < 1-ξ := by
  dsimp only
  have hp : 0 < k := by linarith
  have hq : 0 < 1 - 1 / (100*k) := by
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < 100*k)).mpr (by linarith))
  have hs : 0 < k*100-1 := by linarith
  calc
    _ ≤ 2*(1 / 4 - 1 / k)*(1+1/(10*k)) +
        (1+(10*k+1)/2+2*(1/(100*k))*(10*k+1))/(10*k*(1-1/(100*k))) := by
          gcongr
    _ < _ := by
      field_simp
      nlinarith [sq_nonneg (k-4)]

theorem dyadic_lower {w n : ℝ} (hw : 0 ≤ w) (hn : 1 ≤ n)
    (h : 1 ≤ (n+1)*w) : 1/2 ≤ n*w := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) hw]

theorem dyadic_avoiding_middle {w n : ℝ} (hw : 0 ≤ w) (hn : 1 ≤ n)
    (h : 1 ≤ (n+1)*w) (hgap : 2 ≤ n ∨ 2/3 ≤ w) : 2/3 ≤ n*w := by
  rcases hgap with ha|hb
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha) hw]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hn) hw]

theorem collision_margin {u δ : ℝ} (hu : 0 < u) (hδ : δ ≤ 1/4) :
    2 * δ * u / 3 ≤ u/6 := by nlinarith

theorem trace_three_quarters {x y w : ℝ} (h1 : w ≤ 3*x/2) (h2 : w ≤ x/2+y) :
    w ≤ 3*(x+y)/4 := by linarith

theorem trace_split {x y w : ℝ} (h1 : w ≤ 3*x/2) (h2 : w ≤ x/2+5*y/6) :
    w ≤ 15*(x+y)/22 := by linarith

theorem trace_real_char {x y w : ℝ} (h1 : w ≤ 3*x/2) (h2 : w ≤ x/2+3*y/4) :
    w ≤ 9*(x+y)/14 := by linarith

theorem trace_intermediate {x y w : ℝ} (ha : y ≤ x) (h : w ≤ x/2+7*y/8) :
    w ≤ 11*(x+y)/16 := by linarith

noncomputable def cutoff : ℝ := Real.exp (1/2)

noncomputable def exponent : ℝ := 1/2+1/(2*(1+cutoff))

theorem cutoff_bounds : 8/5 < cutoff ∧ cutoff < 5/3 := by
  have hs : cutoff^2 = Real.exp 1 := by
    unfold cutoff
    rw [sq, ← Real.exp_add]
    norm_num
  have hp : 0 < cutoff := Real.exp_pos _
  constructor
  · nlinarith [Real.exp_one_gt_d9]
  · nlinarith [Real.exp_one_lt_d9]

theorem log_cutoff : Real.log cutoff = 1/2 := by
  exact Real.log_exp _

theorem exponent_bounds : 11/16 < exponent ∧ exponent < 7/10 := by
  obtain ⟨hl,hu⟩ := cutoff_bounds
  have hp : 0 < 2*(1+cutoff) := by linarith
  unfold exponent
  constructor
  · rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp]
    linarith
  · rw [← lt_sub_iff_add_lt', div_lt_iff₀ hp]
    linarith

theorem trace_large_discriminant {x y w : ℝ} (ha : cutoff*y ≤ x)
    (h : w ≤ x/2+y) : w ≤ exponent*(x+y) := by
  have hp : 0 < 2*(1+cutoff) := by linarith [cutoff_bounds.1]
  calc
    _ ≤ x/2+y := h
    _ ≤ exponent*(x+y) := by
      unfold exponent
      rw [add_mul, show 1/(2*(1+cutoff)) * (x+y) = (x+y)/(2*(1+cutoff)) by ring,
        ← sub_le_iff_le_add',
        le_div_iff₀ hp]
      nlinarith

end TraceIdealBounds
