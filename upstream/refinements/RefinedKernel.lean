import RefinedDefect

/-! Integer power inequalities for arbitrary square divisors and cofactors
on the entire Mordell sequence. -/
namespace ABCHeight.Refined
open Real TwoNorms.Benchmark

private theorem high {m b : ℕ} (h : tower m ≤ 6*b) :
    (tower m:ℝ) ≤ log (F b) :=
  (show (tower m:ℝ) ≤ 6*(b:ℝ) by exact_mod_cast h).trans (height_lower b)

private theorem square_log {b h : ℕ} (hh : h^2 ∣ F b) :
    0 < (h:ℝ) ∧ log h + log (R b) ≤ log 377 + log (F b) := by
  have hp : 0 < (h:ℝ) := by
    have := F_pos b
    have hn : h ≠ 0 := by
      intro hx
      simp [hx] at hh
      omega
    positivity
  have hr : 0 < (R b:ℝ) := by exact_mod_cast R_pos b
  have hf : 0 < (F b:ℝ) := by exact_mod_cast F_pos b
  have H := Real.log_le_log (by positivity)
    (show (h:ℝ)*R b ≤ 377*(F b:ℝ) by exact_mod_cast radical_charge hh)
  rw [Real.log_mul hp.ne' hr.ne', Real.log_mul (by norm_num) hf.ne'] at H
  exact ⟨hp,H⟩

theorem divisor_40 {b h : ℕ} (hh : h^2 ∣ F b) (hb : tower 40 ≤ 6*b) :
    h^11 < 377^11 * F b := by
  obtain ⟨hp,hq⟩ := square_log hh
  have hf : 0 < (F b:ℝ) := by exact_mod_cast F_pos b
  have H : (h:ℝ)^11 < 377^11 * (F b:ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hq,mordell_40 (high hb)]
  exact_mod_cast H

theorem divisor_57 {b h : ℕ} (hh : h^2 ∣ F b) (hb : tower 57 ≤ 6*b) :
    h^16 < 377^16 * F b := by
  obtain ⟨hp,hq⟩ := square_log hh
  have hf : 0 < (F b:ℝ) := by exact_mod_cast F_pos b
  have H : (h:ℝ)^16 < 377^16 * (F b:ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hq,mordell_57 (high hb)]
  exact_mod_cast H

theorem kernel_40 {b D Y : ℕ} (h : F b = D*Y^2) (hb : tower 40 ≤ 6*b) :
    F b^9 < 377^22 * D^11 := by
  have hp := F_pos b
  have hd : 0 < D := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
    omega
  have hy : Y^2 ∣ F b := by rw [h]; exact dvd_mul_left _ _
  have hx := divisor_40 hy hb
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (F b^2))
  calc
    _ = D^11 * (Y^11)^2 := by rw [h]; ring
    _ < D^11 * (377^11 * F b)^2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hx (by decide)) (by positivity)
    _ = _ := by ring

theorem kernel_57 {b D Y : ℕ} (h : F b = D*Y^2) (hb : tower 57 ≤ 6*b) :
    F b^14 < 377^32 * D^16 := by
  have hp := F_pos b
  have hd : 0 < D := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
    omega
  have hy : Y^2 ∣ F b := by rw [h]; exact dvd_mul_left _ _
  have hx := divisor_57 hy hb
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (F b^2))
  calc
    _ = D^16 * (Y^16)^2 := by rw [h]; ring
    _ < D^16 * (377^16 * F b)^2 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hx (by decide)) (by positivity)
    _ = _ := by ring


theorem kernel_threshold {b D Y : ℕ} (h : F b = D*Y^2) (hb : tower 40 ≤ 6*b) :
    170^2 * 29^b < D^2 := by
  have hp := F_pos b
  have hd : 0 < D := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, zero_mul] at h
    omega
  have hf : 0 < (F b:ℝ) := by exact_mod_cast hp
  have hc : 9 * log (F b) < 22*log 377 + 11*log D := by
    have H := Real.log_lt_log (by positivity)
      (show (F b:ℝ)^9 < 377^22*(D:ℝ)^11 by exact_mod_cast kernel_40 h hb)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at H
    push_cast at H
    exact H
  have hH : (16777216:ℝ) ≤ log (F b) :=
    (show (16777216:ℝ) ≤ tower 40 by exact_mod_cast tower_large (by decide : 1 ≤ 40)).trans
      (high hb)
  have hl := Real.log_le_log (show (0:ℝ)<((29:ℝ)^b)^2 by positivity)
    (show ((29:ℝ)^b)^2 ≤ (F b:ℝ) by exact_mod_cast (show (29^b)^2 ≤ F b by unfold F; omega))
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have H : (170:ℝ)^2 * 29^b < (D:ℝ)^2 := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow (170:ℝ), Real.log_pow (D:ℝ)]
    push_cast
    linarith only [hc,hH,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<170),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<377)]
  exact_mod_cast H

#print axioms kernel_threshold

#print axioms divisor_40
#print axioms divisor_57
#print axioms kernel_40
#print axioms kernel_57
end ABCHeight.Refined
