import PrefixBounds

/-!
# Capped summation by parts

Only the proper prefixes require recursive bounds. At the endpoint the
excess is multiplied by a number strictly below one.
-/

noncomputable section

open Finset Real

namespace ABCHeight.Descent

def debit (h : ℝ) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ratio h (i+1) * (W (i+1) - W i)

/-- The prefix error at index zero is counted in full. -/
def prefixRatio (h : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else ratio h n

variable {A E h : ℝ} {n : ℕ} {W : ℕ → ℝ}

theorem debit_mono (hh : 0 < h) (n : ℕ) :
    ratio h ((n:ℝ)+1) ≤ prefixRatio h n := by
  by_cases hn : n = 0
  · rw [prefixRatio, ite_eq_left hn]
    exact min_le_left _ _
  rw [prefixRatio, ite_eq_right hn]
  exact min_le_min le_rfl (div_le_div_of_nonneg_left hh.le (by positivity) (by linarith))

theorem debit_le (ha : 0 ≤ A) (hh : 0 < h) (hz : W 0 = 0)
    (hp : ∀ i < n, W i ≤ A*i + E) :
    debit h W n ≤ A * mass h n + E + prefixRatio h n * (W n - (A*n+E)) := by
  induction n with
  | zero => simp [debit, prefixRatio, mass, hz, hh.le]
  | succ i ih =>
    have hstep := mul_le_mul_of_nonpos_right (debit_mono hh i)
      (sub_nonpos.mpr (hp i (by omega)))
    have hd := ih (fun j hj => hp j (by omega))
    have hm := mass_step (show (0:ℝ) < i+1 by positivity) hh
    rw [add_sub_cancel_right] at hm
    rw [debit, sum_range_succ, prefixRatio, ite_eq_right (Nat.succ_ne_zero i), Nat.cast_succ]
    unfold debit at hd
    linarith only [hd, hstep, mul_le_mul_of_nonneg_left hm ha]

theorem finish_prefix {L T : ℝ} (ha : 0 ≤ A) (he : 0 ≤ E) (hh : 0 < h)
    (hs : h < (n : ℝ)) (hz : W 0 = 0)
    (hp : ∀ i < n, W i ≤ A*i + E)
    (hw : W n ≤ L) (hl : L ≤ T + debit h W n)
    (ht : T + A * mass h n + E ≤ A*n) : L ≤ A*n := by
  have hn := lt_trans hh hs
  have hc : ratio h n < 1 := min_lt_of_right_lt ((div_lt_one hn).2 hs)
  have hc' : 0 ≤ ratio h n := le_min zero_le_one (by positivity)
  have hf := debit_le ha hh hz hp
  rw [prefixRatio, ite_eq_right (by exact_mod_cast hn.ne')] at hf
  by_contra! h
  linarith only [hf, hl, ht, mul_le_mul_of_nonneg_left hw hc',
    mul_nonneg hc' he, mul_lt_mul_of_pos_right hc (sub_pos.mpr h)]

end ABCHeight.Descent
