import JetIndex
import JointUniform

/-!
Sharp integer comparisons for the variable jet radius schedule. The affine
majorant is chosen to meet the constant floor at d = 77/8. A little spare
room is reserved for comparing large triples with (1,1,2).
-/
namespace ABCHeight.Jet
open Real Shift TwoNorms.Benchmark

noncomputable def score (d : ℝ) : ℝ := 3.102372*d + 0.375101*log d + 2.29015

noncomputable def clock (d : ℝ) : ℕ := max 33 ⌈score d⌉₊
noncomputable def former (d : ℝ) : ℕ := ⌈64000*d⌉₊

lemma clock_spec {d : ℝ} {j : ℕ} :
    clock d ≤ j ↔ 33 ≤ j ∧ score d ≤ j := by
  rw [clock,max_le_iff,Nat.ceil_le]

lemma coarse_log : 2.2643 < log 9.625 ∧ log 9.625 < 2.2644 := by
  have eq : log 9.625 = 5*log 2 + log 3 - log 10 + log (385/384) := by
    conv => lhs; rw [show (9.625:ℝ)=2^5*3/10*(385/384) by norm_num]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have lo := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 385/384 by norm_num)
  have hi := Real.log_le_sub_one_of_pos (show (0:ℝ) < 385/384 by norm_num)
  norm_num at lo hi
  constructor <;> linarith only [eq,lo,hi,Real.log_two_lt_d9,Real.log_two_gt_d9,
    Real.log_three_lt_d9,Real.log_three_gt_d9,log_ten_bounds.1,log_ten_bounds.2]

lemma score_le {x d : ℝ} (hx : 0 < x) (h : x ≤ d + 0.000001) :
    score x < max 33 (3.2*d + 2.2) := by
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/9.625 by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at ht
  rw [show x/9.625 = 8*x/77 by ring] at ht
  unfold score
  have h₁ : (33:ℝ) ≤ max 33 (3.2*d + 2.2) := le_max_left ..
  have h₂ : 3.2*d + 2.2 ≤ max 33 (3.2*d + 2.2) := le_max_right ..
  linarith only [h,ht,h₁,h₂,coarse_log.2]

lemma discount_index {d : ℝ} (hd : 1 ≤ d) :
    clock (d + 0.000001) ≤ max 33 ⌈3.2*d + 2.2⌉₊ := by
  rw [clock_spec]
  refine ⟨le_max_left .., (score_le (by linarith) le_rfl).le.trans ?_⟩
  exact max_le (by exact_mod_cast (show 33 ≤ max 33 ⌈3.2*d + 2.2⌉₊ from le_max_left ..))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)))

lemma clock_pos {d : ℝ} : 33 ≤ clock d := le_max_left ..

theorem affine_comparison {d x : ℝ} (hx : 0 < x)
    (hu : x ≤ d + 0.000001) (hm : 33 < clock x) :
    18117 * clock x < former d ∧ 20000 * clock x < former (d+1) := by
  have hj : 33 < score x := by
    by_contra! h
    exact hm.not_ge (clock_spec.mpr ⟨le_rfl,by simpa using h⟩)
  have hi : (clock x:ℝ) < score x + 1 := by
    have hh : 33 < ⌈score x⌉₊ := by unfold clock at hm; omega
    rw [clock,max_eq_right hh.le]
    exact Nat.ceil_lt_add_one (by linarith)
  have he := score_le hx hu
  rw [lt_max_iff] at he
  have ha := he.resolve_left (by linarith only [hj])
  have hn : (34:ℝ) ≤ clock x := by exact_mod_cast (show 34 ≤ clock x from hm)
  have hu₁ : 64000*d ≤ former d := Nat.le_ceil _
  have hu₂ : 64000*(d+1) ≤ former (d+1) := Nat.le_ceil _
  constructor
  · exact_mod_cast (show (18117:ℝ) * clock x < former d by
      linarith only [hi,ha,hu₁,hn])
  · exact_mod_cast (show (20000:ℝ) * clock x < former (d+1) by
      linarith only [hi,ha,hu₂])

theorem global_comparison {d x : ℝ} (hd : 2 < d) (hx : 0 < x)
    (hu : x ≤ d + 0.000001) :
    3878 * clock x < former d := by
  by_cases hm : 33 < clock x
  · have := (affine_comparison hx hu hm).1
    omega
  have hf : 64000*d ≤ former d := Nat.le_ceil _
  have hi : (128000:ℝ) < former d := by linarith
  have : 128000 < former d := by exact_mod_cast hi
  omega

/-- The factor 3878 is the best possible global integer factor. -/
theorem sharp_floor :
    clock (2.00001) = 33 ∧ former (2.00001) = 128001 := by
  constructor
  · have hs := score_le (d := 2.00001) (x := 2.00001) (by norm_num) (by norm_num)
    norm_num at hs
    exact le_antisymm (clock_spec.mpr ⟨le_rfl,by norm_num; linarith⟩) clock_pos
  · unfold former
    norm_num

/-- Both integer factors above the floor have a common witness. -/
theorem sharp_comparison :
    clock 9.6251 = 34 ∧ former 9.6251 = 616007 ∧ former (9.6251+1) = 680007 := by
  have hh : 33 < score 9.6251 := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 9.625)
      (by norm_num : (9.625:ℝ) ≤ 9.6251)
    unfold score
    linarith only [this,coarse_log.1]
  have hs := score_le (d := 9.6251) (x := 9.6251) (by norm_num) (by norm_num)
  norm_num at hs
  have hu : clock 9.6251 ≤ 34 := clock_spec.mpr ⟨by decide,by norm_num; linarith⟩
  have hl : ¬clock 9.6251 ≤ 33 := by
    intro h
    have := (clock_spec.mp h).2
    norm_num at this
    linarith
  refine ⟨by omega,?_⟩
  unfold former
  norm_num

end ABCHeight.Jet
