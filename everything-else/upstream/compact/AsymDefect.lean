module

public import AsymSmooth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! Inverting the compact digit cost for the asymmetric count. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational

def scale (H : ℝ) : ℝ := (log (log H)) ^ ((108:ℝ)⁻¹)

theorem scale_pow {H : ℝ} (h : 1 ≤ log H) : scale H ^ (108:ℕ) = log (log H) := by
  simpa [scale] using Real.rpow_inv_natCast_pow (log_nonneg h) (show (108:ℕ) ≠ 0 by decide)

theorem choose {H : ℝ} (hpos : 1 < H) (h : 1 ≤ log H) (hv : 198600 ≤ scale H) :
    ∃ m : ℕ, 100000 ≤ m ∧ Digits.cost (m^2) ≤ H ∧ scale H ≤ 19861/10000*(m:ℝ) := by
  let m := ⌊scale H / (993/500)⌋₊
  have hm : 100000 ≤ m := Nat.le_floor (by push_cast; linarith only [hv])
  have hm' : (100000:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (993/500)*(m:ℝ) ≤ scale H :=
    (le_div_iff₀' (by norm_num : (0:ℝ) < 993/500)).mp
      (Nat.floor_le (by linarith only [hv] : 0 ≤ scale H / (993/500)))
  refine ⟨m,hm,?_,?_⟩
  · refine (Digits.cost_upper (size hm)).trans ?_
    rw [Nat.cast_pow, ← pow_mul, ← le_log_iff_exp_le (zero_lt_one.trans hpos),
      ← le_log_iff_exp_le (log_pos hpos)]
    calc
      _ ≤ ((993/500)*(m:ℝ))^108 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ scale H ^ (108:ℕ) := pow_le_pow_left₀ (by positivity) hu _
      _ = log (log H) := scale_pow h
  · have hl := Nat.lt_floor_add_one (scale H / (993/500))
    change _ < (m:ℝ)+1 at hl
    linarith only [hl,hm']

theorem defect {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (he : a + b = c)
    (hc : Nat.Coprime a b) (hh : 1 < log c) (h : 1 ≤ log (log c)) (hv : 198600 ≤ scale (log c)) :
    (log c - log (radical c) - 32*log (radical (a*b)))*scale (log c) <
      447*log c + 130*log a := by
  let t : Triple := ⟨a,b,c,ha,hab,he,hc⟩
  obtain ⟨m,hm,hH,hv'⟩ := choose hh h hv
  have mp : 0 < m := by omega
  have hx := bound_at certificate t hm hH
  change log c < log (radical c) + 32*log (radical (a*b)) +
      (225*log c + 65*log a)/(m:ℝ) at hx
  have ha0 := Real.log_nonneg (Nat.one_le_cast (α:=ℝ).mpr ha)
  have hc0 : 0 < log c := t.H_pos
  have hx' := (lt_div_iff₀ (by positivity : 0 < (m:ℝ))).mp (sub_lt_iff_lt_add'.mpr hx)
  by_cases hd : 0 ≤ log c - log (radical c) - 32*log (radical (a*b))
  · linear_combination (19861/10000)*hx' +
      (log c - log (radical c) - 32*log (radical (a*b)))*hv' +
      (1275/10000)*hc0 + (9035/10000)*ha0
  · apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hd).le
      ((by norm_num : (0:ℝ) ≤ 198600).trans hv))
    positivity

theorem smooth_defect {b c : ℕ} (hb : 0 < b) (he : 1 + b = c)
    (hr : log (radical b) ≤ 100) (hh : 1 < log c) (h : 1 ≤ log (log c)) (hv : 198600 ≤ scale (log c)) :
    (log c - log (radical c))*scale (log c) < 445*log c := by
  obtain ⟨m,hm,hH,hv'⟩ := choose hh h hv
  have h₀ : 0 < log c := Real.log_pos (by exact_mod_cast (show 1 < c by omega))
  have hx := smooth_fixed hm hb he hr hH
  by_cases hd : 0 ≤ log c - log (radical c)
  · have h' := mul_le_mul_of_nonneg_left hv' hd
    linarith only [h',hx,h₀]
  · apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hd).le
      ((by norm_num : (0:ℝ) ≤ 198600).trans hv))
    positivity

end ABCHeight.Asym
