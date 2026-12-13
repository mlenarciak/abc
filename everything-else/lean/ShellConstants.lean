import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Numerical and algebraic implications in the two-scale bound for abc triples.
The input to the prime dichotomy is the inequality of Paper 22 at three
positive arguments, after multiplication by the nonnegative prime weight.
All quantities in this file are real numbers, with exact comparisons.
-/

namespace ShellConstants

open Real

private lemma exp04 : 1.491 < exp 0.4 := by
  have h := sum_le_exp_of_nonneg (x := 0.4) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp12 : 30001 < exp 12 := by
  calc
    (30001 : ℝ) < 2.7 ^ 12 := by norm_num
    _ ≤ exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    _ = exp 12 := by rw [← exp_nat_mul]; norm_num

/-- At one sample x the prime bound is u ≤ v*x*u + x/(exp x - 1). -/
def Sample (u v x : ℝ) : Prop := u ≤ v*x*u + x / (exp x - 1)

private lemma cap {u v x w L : ℝ} (hu : 0 ≤ u) (hv : v ≤ w) (hx : 0 ≤ x)
    (hL : 0 < L) (hl : L < exp x - 1) (h : Sample u v x) :
    u ≤ w*x*u + x/L := by
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv hx) hu) (div_le_div_of_nonneg_left hx hL hl.le))

private lemma impossible {u v z c : ℝ} (hv : z ≤ v) (hu : u ≤ c)
    (hc : 0 ≤ 1 - c) (hz : 0 ≤ z)
    (h : 1/300 < z*(1-c)) (hdef : v*(1-u) ≤ 1/300) : False := by
  exact (not_le_of_gt h) ((mul_le_mul hv (sub_le_sub_left hu 1) hc
    (hz.trans hv)).trans hdef)

/-- Limit weights v = log p / Λ and u = v_p(abc) Λ / log c, with Λ = T log T. -/
theorem prime_dichotomy {u v : ℝ} (hu : 0 ≤ u)
    (hd : v*(1-u) ≤ 1/300) (h1 : Sample u v 1)
    (h2 : Sample u v 0.4) (h3 : Sample u v 12) :
    (v < 0.05 ∧ u ≤ 0.001) ∨ (0.44 < v ∧ 131/132 ≤ u) := by
  have heu : 1.7 < exp 1 - 1 := by linarith [exp_one_gt_d9]
  rcases lt_or_ge v 0.05 with hv | hv
  · have h := cap hu hv.le (by norm_num) (L := 30000) (by norm_num)
      (by linarith [exp12]) h3
    exact .inl ⟨hv, by linarith⟩
  rcases le_or_gt v 0.25 with h | h
  · have h0 := cap hu h (by norm_num) (by norm_num) heu h1
    exact (impossible (c := 0.8) hv (by linarith) (by norm_num) (by norm_num)
      (by norm_num) hd).elim
  rcases le_or_gt v 0.4 with h' | h'
  · have h0 := cap hu h' (by norm_num) (by norm_num) heu h1
    exact (impossible (c := 0.981) h.le (by linarith) (by norm_num) (by norm_num)
      (by norm_num) hd).elim
  rcases le_or_gt v 0.44 with h'' | h''
  · have h0 := cap hu h'' (by norm_num) (L := 0.491) (by norm_num)
      (by linarith [exp04]) h2
    exact (impossible (c := 0.99) h'.le (by linarith) (by norm_num) (by norm_num)
      (by norm_num) hd).elim
  refine .inr ⟨h'', ?_⟩
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr h'') (sub_pos.mpr hh)]

/-- Small primes carry at most 1/999 of their total deficit as height. -/
theorem small_share {v u : ℝ} (hv : 0 ≤ v) (hu : u ≤ 0.001) :
    v*u ≤ v*(1-u)/999 := by
  nlinarith [mul_nonneg hv (sub_nonneg.mpr hu)]

/-- Bound for the uncovered cost of one vertical difference in units of Λ q. -/
theorem difference_cost {q H R : ℝ} (hq : 0 < q)
    (h : H ≤ (132/131)*q) (hr : 1 - (1/300)/999 ≤ R) :
    H - R*q < 0.00765*q := by
  linarith [mul_le_mul_of_nonneg_right hr hq.le]

/-- Available slack in the complete grid. -/
theorem complete_growth : 7 * exp (-(7 - 0.0075)) < 0.0075 := by
  have h : (2.718:ℝ)^6 ≤ exp 6 := by
    calc
      _ ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 6 := by rw [← exp_nat_mul]; norm_num
  have h' := mul_le_mul h (quadratic_le_exp_of_nonneg (x := 0.9925) (by norm_num))
      (by norm_num) (exp_pos _).le
  rw [← exp_add, show (6 : ℝ) + 0.9925 = 7 - 0.0075 by norm_num] at h'
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith

/-- Available slack in the first 24 percent of the labels. -/
theorem shell_growth : 30 * exp (-((30 - 0.024)*0.24)) < 0.024 := by
  have h : (2.718:ℝ)^7 ≤ exp 7 := by
    calc
      _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 7 := by rw [← exp_nat_mul]; norm_num
  have h' := mul_le_mul h (add_one_le_exp 0.19424) (by norm_num) (exp_pos _).le
  rw [← exp_add, show (7 : ℝ) + 0.19424 = (30 - 0.024)*0.24 by norm_num] at h'
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  linarith

theorem thin_width :
    log (0.9975/0.99) < 0.00758 ∧ 0.00758 < 0.76*log 1.01008 ∧
    56*(0.00758:ℝ) < 1/2 ∧ 1.01008*(0.99:ℝ) < 1 := by
  have h := log_le_sub_one_of_pos (x:=0.9975/0.99) (by norm_num)
  have g := one_sub_inv_le_log_of_pos (x:=1.01008) (by norm_num)
  exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩

theorem rank_rates :
    96*log (1/0.99) < 1 ∧ 56*(log (1/0.99) + 0.00758) < 1 := by
  have h := log_le_sub_one_of_pos (x:=1/0.99) (by norm_num)
  constructor <;> linarith

/-- The two inequalities from the product formula have strict numerical gaps. -/
theorem margins {P cost : ℝ} (hp : P ≤ 1 + 1/300) (hc : cost ≤ 0.00765) :
    0.008*P + 7*cost < 96*0.01*0.07 ∧
    0.025*P + 30*cost + 56*0.0025*(2*0.99+0.14) < 56*0.01*0.99 := by
  constructor <;> linarith

theorem inverse_threshold {α : ℝ} (ha : 300/901 ≤ α) : 1/α ≤ 3+1/300 := by
  rw [div_le_iff₀ (show 0 < α by linarith)]
  linarith

end ShellConstants
