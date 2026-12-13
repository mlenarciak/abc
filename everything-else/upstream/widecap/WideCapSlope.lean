import WideCapIndex

/-!
Sharp integer comparisons for the Bézout schedule. The linear estimate is
tangent to the logarithm at 10 and pays for the discount in the optimizer search.
-/
namespace ABCHeight.WideCap
open Real Shift TwoNorms.Benchmark

noncomputable def score (d : ℝ) : ℝ := 1.403454*d + 0.259686*log d + 1.597

noncomputable def clock (d : ℝ) : ℕ := max 16 ⌈score d⌉₊
noncomputable def former (d : ℝ) : ℕ := ⌈64000*d⌉₊

lemma clock_spec {d : ℝ} {j : ℕ} :
    clock d ≤ j ↔ 16 ≤ j ∧ score d ≤ j := by
  rw [clock,max_le_iff,Nat.ceil_le]

lemma coarse_log : 2.30258 < log 10 ∧ log 10 < 2.30259 := log_ten_bounds

lemma score_le {x d : ℝ} (hx : 0 < x) (h : x ≤ d + 0.000001) :
    score x < max 16 (1.429423*d + 1.93527) := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/10 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at ht
  unfold score
  have h₁ : (16:ℝ) ≤ max 16 (1.429423*d + 1.93527) := le_max_left ..
  have h₂ : 1.429423*d + 1.93527 ≤ max 16 (1.429423*d + 1.93527) := le_max_right ..
  linarith only [h,ht,h₁,h₂,coarse_log.2,hx]

lemma discount_index {d : ℝ} (hd : 1 ≤ d) :
    clock (d + 0.000001) ≤ max 16 ⌈1.429423*d + 1.93527⌉₊ := by
  rw [clock_spec]
  refine ⟨le_max_left .., (score_le (by linarith) le_rfl).le.trans ?_⟩
  exact max_le (by exact_mod_cast (show 16 ≤ max 16 ⌈1.429423*d + 1.93527⌉₊ from le_max_left ..))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))

lemma clock_pos {d : ℝ} : 16 ≤ clock d := le_max_left ..

theorem affine_comparison {d x : ℝ} (hx : 0 < x)
    (hu : x ≤ d + 0.000001) (hm : 16 < clock x) :
    37042 * clock x < former d ∧ 40807 * clock x < former (d+1) := by
  have hj : 16 < score x := by
    by_contra! h
    exact hm.not_ge (clock_spec.mpr ⟨le_rfl,by simpa using h⟩)
  have hi : (clock x:ℝ) < score x + 1 := by
    have hh : 16 < ⌈score x⌉₊ := by unfold clock at hm; omega
    rw [clock,max_eq_right hh.le]
    exact Nat.ceil_lt_add_one (by linarith)
  have he := score_le hx hu
  rw [lt_max_iff] at he
  have ha := he.resolve_left (by linarith only [hj])
  have hn : (17:ℝ) ≤ clock x := by exact_mod_cast (show 17 ≤ clock x from hm)
  have hu₁ : 64000*d ≤ former d := Nat.le_ceil _
  have hu₂ : 64000*(d+1) ≤ former (d+1) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (37042:ℝ) * clock x < former d by
      linarith only [hi,ha,hu₁,hn])
  · exact_mod_cast (show (40807:ℝ) * clock x < former (d+1) by
      linarith only [hi,ha,hu₂,hn])

theorem global_comparison {d x : ℝ} (hd : 2 < d) (hx : 0 < x)
    (hu : x ≤ d + 0.000001) :
    8000 * clock x < former d := by
  by_cases hm : 16 < clock x
  · have := (affine_comparison hx hu hm).1
    omega
  have hf : 64000*d ≤ former d := Nat.le_ceil _
  have hi : (128000:ℝ) < former d := by linarith
  have : 128000 < former d := by exact_mod_cast hi
  omega

/-- The factor 8000 is the best possible global integer factor. -/
theorem sharp_floor :
    clock (2.00001) = 16 ∧ former (2.00001) = 128001 := by
  constructor
  · have hs := score_le (d := 2.00001) (x := 2.00001) (by norm_num) (by norm_num)
    norm_num at hs
    exact le_antisymm (clock_spec.mpr ⟨le_rfl,by norm_num; linarith⟩) clock_pos
  · unfold former
    norm_num

/-- Both integer factors above the floor have a common witness. -/
theorem sharp_comparison :
    clock 9.83952 = 17 ∧ former 9.83952 = 629730 ∧ former (9.83952+1) = 693730 := by
  have hh : 16 < score 9.83952 := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 9.83952/10 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at ht
    unfold score
    linarith only [ht,coarse_log.1]
  have hs := score_le (d := 9.83952) (x := 9.83952) (by norm_num) (by norm_num)
  norm_num at hs
  have hu : clock 9.83952 ≤ 17 := clock_spec.mpr ⟨by decide,by norm_num; linarith⟩
  have hl : ¬clock 9.83952 ≤ 16 := by
    intro h
    have := (clock_spec.mp h).2
    norm_num at this
    linarith
  refine ⟨by omega,?_⟩
  unfold former
  norm_num

end ABCHeight.WideCap
