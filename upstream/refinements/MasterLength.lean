import PowerMass
import CostComparison

/-! Estimates common to all the length and transport schedules. -/
namespace ABCHeight.Powers
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational Real

/-- A convenient master length at any real parameter. -/
noncomputable def master (t : ℝ) : ℕ := max (10^10) ⌈exp t⌉₊

theorem master_ge (t : ℝ) : (10:ℝ)^10 ≤ master t := by
  exact_mod_cast (show 10^10 ≤ master t from le_max_left _ _)

theorem master_pos (t : ℝ) : 0 < (master t:ℝ) := by linarith [master_ge t]

theorem master_floor : master (921/40) = 10^10 := by
  unfold master
  rw [max_eq_left]
  rw [Nat.ceil_le, ← Real.le_log_iff_exp_le (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, Nat.cast_ofNat]
  linarith [log_ten_bounds.1]

theorem master_log (t : ℝ) : t ≤ log (master t) := by
  rw [Real.le_log_iff_exp_le (master_pos t)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

noncomputable def clock (t : ℝ) := t + 321/125

theorem clock_pos {t : ℝ} (ht : 23 ≤ t) : 0 < clock t := by unfold clock; linarith

theorem master_cost {t : ℝ} (ht : 23 ≤ t) : (43:ℝ) * (clock t)^2 * 125 ≤ master t := by
  have ht0 : 0 < t := by linarith
  have h := Real.pow_div_factorial_le_exp t ht0.le 10
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23) ht 8
  have h6 : (43:ℝ)*125*2*3628800 ≤ t^8 := by linarith only [hl]
  have hc : (clock t)^2 ≤ 2*t^2 := by
    have hu : clock t ≤ 5/4*t := by unfold clock; linarith
    linarith only [pow_le_pow_left₀ (clock_pos ht).le hu 2, sq_nonneg t]
  have h10 : 43*(clock t)^2*125 ≤ t^10/3628800 := by
    linarith only [hc,mul_le_mul_of_nonneg_right h6 (sq_nonneg t)]
  norm_num [Nat.factorial] at h
  exact h10.trans (h.trans ((Real.le_log_iff_exp_le (master_pos t)).mp (master_log t)))

theorem overhead {t η : ℝ} (ht : 23 ≤ t) (h : 2 ≤ η * clock t) :
    43/(master t : ℝ) ≤ η/(250 * clock t) := by
  have ht0 := clock_pos ht
  calc
    _ ≤ 1/(125*(clock t)^2) := by
      rw [div_le_div_iff₀ (master_pos t) (by positivity)]
      linarith only [master_cost ht]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h ht0.le]

theorem budget {t B η : ℝ} (ht : 23 ≤ t) (hb : 2 ≤ B) (hη : 0 < η)
    (h : B - 48/125*η ≤ η*t) :
    (B + 109/50*η)*(1/clock t) + 43/(master t : ℝ) ≤ η := by
  have ht0 := clock_pos ht
  have hτ := overhead ht (by unfold clock; linarith : 2 ≤ η*clock t)
  apply (add_le_add le_rfl hτ).trans
  field_simp
  unfold clock
  linarith

theorem general_budget {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η)
    (h : 327/100 - 641/250*η ≤ η*t) :
    327/100*(1/clock t) + 43/(master t : ℝ) ≤ η := by
  have ht0 := clock_pos ht
  have hτ := overhead ht (by unfold clock; linarith : 2 ≤ η*clock t)
  apply (add_le_add le_rfl hτ).trans
  field_simp
  unfold clock
  linarith

theorem quartic_budget {t δ : ℝ} (ht : 23 ≤ t) (hd : 0 < δ)
    (h : 109/5 - 48/125*δ ≤ δ*t) :
    (109/40 + 109/400*δ)*(1/clock t) + 43/(master t : ℝ) ≤ δ/8 := by
  have hh := budget ht (by norm_num : (2:ℝ) ≤ 109/40)
    (show 0 < δ/8 by positivity) (by linarith)
  convert hh using 1
  ring

#print axioms general_budget
#print axioms quartic_budget
end ABCHeight.Powers
