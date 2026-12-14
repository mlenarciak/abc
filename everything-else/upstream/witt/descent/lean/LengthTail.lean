import PrefixBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A centered logarithm bound for the length

A single term of the logarithm series bounds each harmonic increment.
The resulting length estimate applies at every index above the finite table.
-/

noncomputable section

open Real

namespace ABCHeight.Descent

variable {x A κ : ℝ}

theorem log_half (hx : 0 ≤ x) :
    1/(x+1) ≤ log (x+1+1/2) - log (x+1/2) := by
  let t := 1 / (2 * (x+1))
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t < 1 := by unfold t; exact (div_lt_one (by positivity)).mpr (by linarith)
  have he : (1+t)/(1-t) = (x+1+1/2)/(x+1/2) := by
    refine (div_eq_div_iff (by linarith : 1-t ≠ 0) (by positivity)).2 ?_
    unfold t
    field_simp
    ring
  have hs := sum_range_le_log_div ht ht' 1
  rw [Finset.sum_range_one, he, log_div (by positivity) (by positivity)] at hs
  norm_num at hs
  rw [show 1/(x+1) = 2*t by unfold t; field_simp]
  linarith only [hs]

def ceiling (A κ x : ℝ) : ℝ := 2*A * (log (x+1/2) - 1 - κ)

theorem ceiling_step (ha : 0 ≤ A) (hx : 0 ≤ x) :
    ceiling A κ x + 2*A/(x+1) ≤ ceiling A κ (x+1) := by
  rw [show 2*A/(x+1) = 2*A*(1/(x+1)) by ring]
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_left (log_half hx) ha]

theorem ceiling_last (ha : 0 ≤ A) (hx : 0 ≤ x) :
    ceiling A κ x + 2*A ≤ 2*A * (log (x+1) - κ) := by
  have hl := log_le_log (show 0 < x+1/2 by positivity) (show x+1/2 ≤ x+1 by linarith)
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_left hl ha]

variable {base n : ℕ} {S d : ℕ → ℝ}

/-- The recurrence uses the sum of all the degrees through index `i`,
including degree zero, divided by `i`. -/
structure Tail (S d : ℕ → ℝ) (base n : ℕ) (A κ : ℝ) : Prop where
  start : S base ≤ ceiling A κ base
  bound : ∀ i, base ≤ i → i ≤ n →
    d (i+1) ≤ S i + 2*A
  update : ∀ i, base ≤ i → i < n →
    S (i+1) ≤ S i + (d (i+1) - S i) / ((i:ℝ)+1)

theorem Tail.limit (H : Tail S d base n A κ)
    (ha : 0 ≤ A) :
    ∀ i, base ≤ i → i ≤ n → S i ≤ ceiling A κ i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => H.start
  | succ i hi ih =>
    intro h
    have H₁ := H.bound i hi (by omega)
    have H₂ := H.update i hi (by omega)
    rw [Nat.cast_succ]
    refine le_trans ?_ (ceiling_step ha (Nat.cast_nonneg i))
    have hc := div_le_div_of_nonneg_right
      (sub_le_iff_le_add'.2 H₁) (by positivity : 0 ≤ (i:ℝ)+1)
    linarith only [hc, H₂, ih (by omega)]

theorem Tail.length (H : Tail S d base n A κ) (ha : 0 < A)
    (hn : base ≤ n)
    {ε : ℝ} (he : 0 < ε) (hd : d (n+1) = 1/ε) :
    1/(2*A*ε) + κ ≤ log ((n:ℝ)+1) := by
  have H₁ := H.limit ha.le n hn (le_refl n)
  have H₂ := H.bound n hn (le_refl _)
  have hc := ceiling_last (κ := κ) ha.le (Nat.cast_nonneg n)
  have ht : 1/ε ≤ 2*A * (log ((n:ℝ)+1) - κ) := by linarith only [hd, H₁, H₂, hc]
  field_simp at ht ⊢
  linarith

end ABCHeight.Descent
