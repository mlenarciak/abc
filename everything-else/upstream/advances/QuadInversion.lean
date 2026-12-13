module

public import QuadBenchmark
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit inversion with an iterated-logarithm improvement. -/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational

/-- No additional constant is needed in replacing the ceiling by a real upper bound. -/
lemma ratio_mono {x y : ℝ} (hx : 36 ≤ x) (hxy : x ≤ y) : ratio x ≤ ratio y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx1 : 1 ≤ log x := by
    rw [le_log_iff_exp_le hx0]
    linarith only [exp_one_lt_d9,hx]
  have hy1 : 0 < log y := log_pos (by linarith)
  have he := log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [log_div hy0.ne' hx0.ne',show y/x-1=(y-x)/x by field_simp] at he
  unfold ratio
  rw [div_le_div_iff₀ (by linarith only [hx1]) hy1]
  linarith only [(le_div_iff₀ hx0).mp he,mul_le_mul_of_nonneg_right hx1 (sub_nonneg.mpr hxy)]

theorem benchmark_joint_explicit {n : ℕ} (hH : cutoff (10^16) ≤ log (1+169*29^(2*n):ℕ)) :
    let N := 1+169*29^(2*n)
    let H := log (N:ℕ)
    loss N/(13*ratio (1+log (scale H))) + second N/32 < (12021/1000)*H/scale H := by
  let N := 1+169*29^(2*n)
  let H := log (N:ℕ)
  obtain ⟨m,hm,hH',hlo,hk,hx⟩ := choose hH
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hk0 := ratio_pos hm
  have hp : 0 < H := (exp_pos _).trans_le hH
  have hlo' : 0 < scale H := hm0.trans_le hlo
  have hy : 0 ≤ H/scale H := by positivity
  refine lt_of_le_of_lt ?_ ((benchmark_joint hm hH').trans_le ?_)
  · exact add_le_add (div_le_div_of_nonneg_left (loss_nonneg (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left (ratio_mono (order_lo hm) hk) (by norm_num))) le_rfl
  · change H/(m:ℝ) ≤ (100001/100000)*(H/scale H) at hx
    change (601/50)*H/(m:ℝ) ≤ (12021/1000)*H/scale H
    simp only [div_eq_mul_inv] at hx hy ⊢
    linarith only [hx,hy]

theorem benchmark_explicit {n : ℕ} (hH : cutoff (10^16) ≤ log (1+169*29^(2*n):ℕ)) :
    let H := log (1+169*29^(2*n):ℕ)
    loss (1+169*29^(2*n)) < (156273/1000)*ratio (1+log (scale H))*H/scale H := by
  let N := 1+169*29^(2*n)
  let H := log (N:ℕ)
  obtain ⟨m,hm,_,_,hk,_⟩ := choose hH
  have hh : 0 < ratio (1+log (scale H)) :=
    (ratio_pos hm).trans_le (ratio_mono (order_lo hm) hk)
  have he : 0 ≤ second N/32 :=
    div_nonneg (second_nonneg (by unfold N; positivity)) (by positivity)
  have hx := (div_lt_iff₀ (by positivity : 0 < 13*ratio (1+log (scale H)))).mp
    (lt_of_le_of_lt (le_add_of_nonneg_right he) (benchmark_joint_explicit hH))
  change loss N < (12021/1000)*H/scale H*(13*ratio (1+log (scale H))) at hx
  change loss N < (156273/1000)*ratio (1+log (scale H))*H/scale H
  convert hx using 1
  ring

theorem benchmark_square_explicit {n d : ℕ} (hH : cutoff (10^16) ≤ log (1+169*29^(2*n):ℕ))
    (hd : d^2 ∣ 1+169*29^(2*n)) :
    let H := log (1+169*29^(2*n):ℕ)
    log d < (156273/1000)*ratio (1+log (scale H))*H/scale H :=
  (square_charge (by positivity) hd).trans_lt (benchmark_explicit hH)

theorem benchmark_powerful_explicit {n d : ℕ} (hH : cutoff (10^16) ≤ log (1+169*29^(2*n):ℕ))
    (hd : d ∣ 1+169*29^(2*n)) (hp : (radical d)^2 ∣ d) :
    let H := log (1+169*29^(2*n):ℕ)
    log d < (312546/1000)*ratio (1+log (scale H))*H/scale H := by
  intro H
  have h := benchmark_explicit hH
  change loss (1+169*29^(2*n)) < (156273/1000)*ratio (1+log (scale H))*H/scale H at h
  linear_combination powerful_charge (by positivity) hd hp + 2*h

#print axioms benchmark_joint_explicit
#print axioms benchmark_square_explicit
#print axioms benchmark_powerful_explicit
end ABCHeight.Quad
