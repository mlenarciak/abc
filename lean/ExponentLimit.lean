import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
The one-third constant in Paper 18, starting from the estimate in its
Theorem 1 and the elementary constraint that the three selected
log-radicals have sum at most U. The determinant estimate is an input.
-/

open Filter
open scoped Topology

namespace ExponentProfile

theorem least_of_three {a b c U : ℝ} (h : a + b + c ≤ U) :
    min a (min b c) ≤ U / 3 := by
  have ha := min_le_left a (min b c)
  have hb := (min_le_right a (min b c)).trans (min_le_left b c)
  have hc := (min_le_right a (min b c)).trans (min_le_right b c)
  linarith

theorem log_ratio_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.log (2 + x) ≤ y / Real.log (2 + y) := by
  have a : 0 < 2 + x := by linarith
  have b : 0 < 2 + y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne', show (2 + y) / (2 + x) - 1 =
        (2 + y - (2 + x)) / (2 + x) by rw [sub_div, div_self a.ne']] at h
  have hlow : x / (2 + x) ≤ Real.log (2 + x) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos a)
    field_simp
    linarith
  rw [div_le_div_iff₀ (Real.log_pos (by linarith)) (Real.log_pos (by linarith))]
  have h1 := mul_le_mul_of_nonneg_left h hx
  have h2 := mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hxy)
  rw [show (y - x) * (x / (2 + x)) = x * ((2 + y - (2 + x)) / (2 + x))
        by ring] at h2
  linarith

noncomputable def scale (u : ℝ) :=
  (1 / 3 : ℝ) / (1 - Real.log 3 / Real.log u) +
    Real.sqrt (8 / 3 * (Real.log u ^ 3 / u))

theorem scale_bound {u v : ℝ} (hu : 3 < u) (hv : 0 ≤ v) (hle : v ≤ u / 3) :
    (v / Real.log (2 + v) + Real.sqrt (8 / 3 * u * Real.log u)) *
      Real.log u / u ≤ scale u := by
  have hu0 : 0 < u := by linarith
  have hlog := Real.log_pos (show 1 < u by linarith)
  have h3 := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) hu
  have h1 : v / Real.log (2 + v) ≤ (u / 3) / (Real.log u - Real.log 3) := by
    apply (log_ratio_mono hv hle).trans
    apply div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr h3)
    rw [← Real.log_div hu0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  unfold scale
  rw [add_mul, add_div]
  apply add_le_add
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlog.le) hu0.le).trans
    have hdiff : Real.log u - Real.log 3 ≠ 0 := by linarith
    have hden : 1 - Real.log 3 / Real.log u ≠ 0 := sub_ne_zero.mpr
      (ne_of_gt ((div_lt_one hlog).mpr h3))
    apply le_of_eq
    field_simp
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp

theorem scale_limit : Tendsto scale atTop (𝓝 (1 / 3 : ℝ)) := by
  have h := Real.tendsto_log_atTop.const_div_atTop (Real.log 3)
  have h1 : Tendsto (fun u : ℝ => 1 - Real.log 3 / Real.log u) atTop (𝓝 1) := by
    simpa using h.const_sub 1
  have h2 : Tendsto (fun u : ℝ => Real.log u ^ 3 / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have h3 := (h2.const_mul (8 / 3 : ℝ)).sqrt
  have h4 := (tendsto_const_nhds (x := (1 / 3 : ℝ))).div h1 one_ne_zero
  unfold scale
  simpa using h4.add h3

/-- An eventual upper bound at every constant strictly above one third. -/
theorem one_third {u v y err : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ u n / 3 ∧
        y n ≤ (1 + err n) * (v n / Real.log (2 + v n) +
                              Real.sqrt (8 / 3 * u n * Real.log (u n))))
    {d : ℝ} (hd : 1 / 3 < d) :
    ∀ᶠ n in atTop, y n * Real.log (u n) / u n < d := by
  have h1 : Tendsto (fun n => 1 + err n) atTop (𝓝 1) := by
    simpa using he.const_add 1
  have h2 : Tendsto (fun n => (1 + err n) * scale (u n)) atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa using h1.mul (scale_limit.comp hu)
  filter_upwards [h, hu.eventually (eventually_gt_atTop 3), h1.eventually
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1)), h2.eventually (gt_mem_nhds hd)]
    with n hn h3 he' hlt
  obtain ⟨hv, hv', hy⟩ := hn
  have hu0 : 0 < u n := by linarith
  have hlog := Real.log_pos (show 1 < u n by linarith)
  apply lt_of_le_of_lt _ hlt
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy hlog.le) hu0.le).trans
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (scale_bound h3 hv hv') (le_of_lt he')

end ExponentProfile
