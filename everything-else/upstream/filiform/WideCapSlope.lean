import WideCapIndex

/-!
Sharp integer comparisons for the Bézout schedule. The linear estimate is
tangent to the logarithm at 81/8 and pays for the discount in the optimizer search.
-/
namespace ABCHeight.WideCap
open Real Shift TwoNorms.Benchmark

noncomputable def score (d : ℝ) : ℝ := 1.034124*d + 0.259686*log d + 1.9025

noncomputable def clock (d : ℝ) : ℕ := max 13 ⌈score d⌉₊
noncomputable def former (d : ℝ) : ℕ := ⌈64000*d⌉₊

lemma clock_spec {d : ℝ} {j : ℕ} :
    clock d ≤ j ↔ 13 ≤ j ∧ score d ≤ j := by
  rw [clock,max_le_iff,Nat.ceil_le]

lemma coarse_log : 2.31500760 < log 10.125 ∧ log 10.125 < 2.31500763 := by
  have eq : log 10.125 = 4*log 3 - 3*log 2 := by
    conv => lhs; rw [show (10.125:ℝ)=3^4/2^3 by norm_num]
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  constructor <;> linarith only [eq,Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_three_lt_d9,Real.log_three_gt_d9]

lemma score_le {x d : ℝ} (hx : 0 < x) (h : x ≤ d + 0.000001) :
    score x < max 13 (1.059772*d + 2.243991) := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/10.125 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at ht
  rw [show x/10.125 = 8*x/81 by ring] at ht
  unfold score
  have h₁ : (13:ℝ) ≤ max 13 (1.059772*d + 2.243991) := le_max_left ..
  have h₂ : 1.059772*d + 2.243991 ≤ max 13 (1.059772*d + 2.243991) := le_max_right ..
  linarith only [h,ht,h₁,h₂,coarse_log.2,hx]

lemma discount_index {d : ℝ} (hd : 1 ≤ d) :
    clock (d + 0.000001) ≤ max 13 ⌈1.059772*d + 2.243991⌉₊ := by
  rw [clock_spec]
  refine ⟨le_max_left .., (score_le (by linarith) le_rfl).le.trans ?_⟩
  exact max_le (by exact_mod_cast (show 13 ≤ max 13 ⌈1.059772*d + 2.243991⌉₊ from le_max_left ..))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))

lemma clock_pos {d : ℝ} : 13 ≤ clock d := le_max_left ..

theorem affine_comparison {d x : ℝ} (hx : 0 < x)
    (hu : x ≤ d + 0.000001) (hm : 13 < clock x) :
    46397 * clock x < former d ∧ 50968 * clock x < former (d+1) := by
  have hj : 13 < score x := by
    by_contra! h
    exact hm.not_ge (clock_spec.mpr ⟨le_rfl,by simpa using h⟩)
  have hi : (clock x:ℝ) < score x + 1 := by
    have hh : 13 < ⌈score x⌉₊ := by unfold clock at hm; omega
    rw [clock,max_eq_right hh.le]
    exact Nat.ceil_lt_add_one (by linarith)
  have he := score_le hx hu
  rw [lt_max_iff] at he
  have ha := he.resolve_left (by linarith only [hj])
  have hn : (14:ℝ) ≤ clock x := by exact_mod_cast (show 14 ≤ clock x from hm)
  have hu₁ : 64000*d ≤ former d := Nat.le_ceil _
  have hu₂ : 64000*(d+1) ≤ former (d+1) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (46397:ℝ) * clock x < former d by
      linarith only [hi,ha,hu₁,hn])
  · exact_mod_cast (show (50968:ℝ) * clock x < former (d+1) by
      linarith only [hi,ha,hu₂,hn])

theorem global_comparison {d x : ℝ} (hd : 2 < d) (hx : 0 < x)
    (hu : x ≤ d + 0.000001) :
    9846 * clock x < former d := by
  by_cases hm : 13 < clock x
  · have := (affine_comparison hx hu hm).1
    omega
  have hf : 64000*d ≤ former d := Nat.le_ceil _
  have hi : (128000:ℝ) < former d := by linarith
  have : 128000 < former d := by exact_mod_cast hi
  omega

/-- The factor 9846 is the best possible global integer factor. -/
theorem sharp_floor :
    clock (2.00001) = 13 ∧ former (2.00001) = 128001 := by
  constructor
  · have hs := score_le (d := 2.00001) (x := 2.00001) (by norm_num) (by norm_num)
    norm_num at hs
    exact le_antisymm (clock_spec.mpr ⟨le_rfl,by norm_num; linarith⟩) clock_pos
  · unfold former
    norm_num

/-- Both integer factors above the floor have a common witness. -/
theorem sharp_comparison :
    clock 10.14937 = 14 ∧ former 10.14937 = 649560 ∧ former (10.14937+1) = 713560 := by
  have hh : 13 < score 10.14937 := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 10.14937/10.125 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at ht
    unfold score
    linarith only [ht,coarse_log.1]
  have hs := score_le (d := 10.14937) (x := 10.14937) (by norm_num) (by norm_num)
  norm_num at hs
  have hu : clock 10.14937 ≤ 14 := clock_spec.mpr ⟨by decide,by norm_num; linarith⟩
  have hl : ¬clock 10.14937 ≤ 13 := by
    intro h
    have := (clock_spec.mp h).2
    norm_num at this
    linarith
  refine ⟨by omega,?_⟩
  unfold former
  norm_num

end ABCHeight.WideCap
