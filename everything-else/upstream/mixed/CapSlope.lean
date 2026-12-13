import CapIndex

/-!
Sharp integer comparisons for the mixed-cap schedule. The linear estimate is
tangent to the logarithm at 9.72 and pays for the discount in the optimizer search.
-/
namespace ABCHeight.Cap
open Real Shift TwoNorms.Benchmark

noncomputable def score (d : ℝ) : ℝ := 1.698918*d + 0.259686*log d + 1.85013

noncomputable def clock (d : ℝ) : ℕ := max 19 ⌈score d⌉₊
noncomputable def former (d : ℝ) : ℕ := ⌈64000*d⌉₊

lemma clock_spec {d : ℝ} {j : ℕ} :
    clock d ≤ j ↔ 19 ≤ j ∧ score d ≤ j := by
  rw [clock,max_le_iff,Nat.ceil_le]

lemma coarse_log : 2.27417 < log 9.72 ∧ log 9.72 < 2.27420 := by
  have eq : log 9.72 = 5*log 3 + 2*log 2 - 2*log 10 := by
    conv => lhs; rw [show (9.72:ℝ)=3^5*2^2/10^2 by norm_num]
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  constructor <;> linarith only [eq,Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_three_lt_d9,Real.log_three_gt_d9,log_ten_bounds.1,log_ten_bounds.2]

lemma score_le {x d : ℝ} (hx : 0 < x) (h : x ≤ d + 0.000001) :
    score x < max 19 (1.73*d + 2.138555) := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/9.72 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at ht
  rw [show x/9.72 = 25*x/243 by ring] at ht
  unfold score
  have h₁ : (19:ℝ) ≤ max 19 (1.73*d + 2.138555) := le_max_left ..
  have h₂ : 1.73*d + 2.138555 ≤ max 19 (1.73*d + 2.138555) := le_max_right ..
  linarith only [h,ht,h₁,h₂,coarse_log.2]

lemma discount_index {d : ℝ} (hd : 1 ≤ d) :
    clock (d + 0.000001) ≤ max 19 ⌈1.73*d + 2.138555⌉₊ := by
  rw [clock_spec]
  refine ⟨le_max_left .., (score_le (by linarith) le_rfl).le.trans ?_⟩
  exact max_le (by exact_mod_cast (show 19 ≤ max 19 ⌈1.73*d + 2.138555⌉₊ from le_max_left ..))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))

lemma clock_pos {d : ℝ} : 19 ≤ clock d := le_max_left ..

theorem affine_comparison {d x : ℝ} (hx : 0 < x)
    (hu : x ≤ d + 0.000001) (hm : 19 < clock x) :
    31188 * clock x < former d ∧ 34388 * clock x < former (d+1) := by
  have hj : 19 < score x := by
    by_contra! h
    exact hm.not_ge (clock_spec.mpr ⟨le_rfl,by simpa using h⟩)
  have hi : (clock x:ℝ) < score x + 1 := by
    have hh : 19 < ⌈score x⌉₊ := by unfold clock at hm; omega
    rw [clock,max_eq_right hh.le]
    exact Nat.ceil_lt_add_one (by linarith)
  have he := score_le hx hu
  rw [lt_max_iff] at he
  have ha := he.resolve_left (by linarith only [hj])
  have hn : (20:ℝ) ≤ clock x := by exact_mod_cast (show 20 ≤ clock x from hm)
  have hu₁ : 64000*d ≤ former d := Nat.le_ceil _
  have hu₂ : 64000*(d+1) ≤ former (d+1) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (31188:ℝ) * clock x < former d by
      linarith only [hi,ha,hu₁,hn])
  · exact_mod_cast (show (34388:ℝ) * clock x < former (d+1) by
      linarith only [hi,ha,hu₂,hn])

theorem global_comparison {d x : ℝ} (hd : 2 < d) (hx : 0 < x)
    (hu : x ≤ d + 0.000001) :
    6736 * clock x < former d := by
  by_cases hm : 19 < clock x
  · have := (affine_comparison hx hu hm).1
    omega
  have hf : 64000*d ≤ former d := Nat.le_ceil _
  have hi : (128000:ℝ) < former d := by linarith
  have : 128000 < former d := by exact_mod_cast hi
  omega

/-- The factor 6736 is the best possible global integer factor. -/
theorem sharp_floor :
    clock (2.00001) = 19 ∧ former (2.00001) = 128001 := by
  constructor
  · have hs := score_le (d := 2.00001) (x := 2.00001) (by norm_num) (by norm_num)
    norm_num at hs
    exact le_antisymm (clock_spec.mpr ⟨le_rfl,by norm_num; linarith⟩) clock_pos
  · unfold former
    norm_num

/-- Both integer factors above the floor have a common witness. -/
theorem sharp_comparison :
    clock 9.74656 = 20 ∧ former 9.74656 = 623780 ∧ former (9.74656+1) = 687780 := by
  have hh : 19 < score 9.74656 := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 9.74656/9.72 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at ht
    unfold score
    linarith only [ht,coarse_log.1]
  have hs := score_le (d := 9.74656) (x := 9.74656) (by norm_num) (by norm_num)
  norm_num at hs
  have hu : clock 9.74656 ≤ 20 := clock_spec.mpr ⟨by decide,by norm_num; linarith⟩
  have hl : ¬clock 9.74656 ≤ 19 := by
    intro h
    have := (clock_spec.mp h).2
    norm_num at this
    linarith
  refine ⟨by omega,?_⟩
  unfold former
  norm_num

end ABCHeight.Cap
