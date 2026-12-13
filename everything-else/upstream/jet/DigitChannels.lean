module

public import AspectScale

/- Explicit width and exact height gap for the digit encoder.
   The formulas for mstar and separation are those in DigitTransport.Scale,
   adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport

open Real

/-- Dimension of the digit alphabet when the grouping cutoff is 3s. -/
def axisCount (s k : ℕ) := 1 + 9 * s * (k + 1)

/-- The smallest dyadic size covering the alphabet. -/
def width (s k : ℕ) := 2 ^ Nat.clog 2 (axisCount s k)

def tests (s k : ℕ) : ℕ :=
  ⌈exp (40 * ((width s k ^ 2 : ℕ) : ℝ) * (16000000000000000000000000 * (s : ℝ)^43 * packetScale s))⌉₊

def gap (s k : ℕ) : ℝ := 1 + 64 * tests s k / (1 / (s : ℝ))

theorem axis_le_width (s k : ℕ) : axisCount s k ≤ width s k :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem k_le_width {s : ℕ} (hs : 0 < s) (k : ℕ) : k ≤ width s k := by
  apply le_trans _ (axis_le_width s k)
  have := Nat.le_mul_of_pos_left (k + 1) (show 0 < 9 * s by positivity)
  unfold axisCount
  omega

theorem width_pos (s k : ℕ) : 0 < width s k :=
  pow_pos (by decide) _

theorem width_lt_twice (s k : ℕ) : width s k < 2 * axisCount s k := by
  by_cases h : 1 < axisCount s k
  · have hc := Nat.clog_pos (by decide : 1 < 2) h
    have hu := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    refine lt_of_eq_of_lt ?_ (Nat.mul_lt_mul_of_pos_left hu (by decide : 0 < 2))
    unfold width
    rw [← pow_succ']
    congr 1
    exact (Nat.succ_pred_eq_of_pos hc).symm
  · have x : axisCount s k = 1 := by unfold axisCount at *; omega
    simp [width, x]

theorem width_le {s k : ℕ} (hs : 1 ≤ s) (hk : 40 * s ≤ k) :
    width s k ≤ 20 * s * k := by
  refine (width_lt_twice _ _).le.trans ?_
  unfold axisCount
  nlinarith only [hs,hk,Nat.mul_le_mul_left s hk, Nat.le_mul_of_pos_left s hs]

theorem width_mono (s : ℕ) {j k : ℕ} (hj : j ≤ k) : width s j ≤ width s k := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.clog_mono_right
  unfold axisCount
  gcongr

theorem gap_pos (s k : ℕ) : 0 < gap s k := by
  unfold gap
  positivity

theorem gap_mono (s : ℕ) {j k : ℕ} (hj : j ≤ k) : gap s j ≤ gap s k := by
  have hw := width_mono s hj
  have := packetScale_pos s
  unfold gap tests
  gcongr

theorem tests_le_gap {s : ℕ} (hs : 1 ≤ (s : ℝ)) (k : ℕ) : (tests s k : ℝ) ≤ gap s k := by
  rw [gap,one_div,div_inv_eq_mul]
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 64)).trans
    (le_mul_of_one_le_right (by positivity) hs)

theorem base_of_gap {s k : ℕ} {X : ℝ} (hs : 1 ≤ (s : ℝ))
    (hX : 0 < X) (h : gap s k ≤ X^5) : exp ((k : ℝ)^2) ≤ X := by
  apply (pow_le_pow_iff_left₀ (exp_pos _).le hX.le (by decide : 5 ≠ 0)).mp
  refine le_trans ?_ ((Nat.le_ceil _).trans ((tests_le_gap hs k).trans h))
  have hs' : 1 ≤ s := by exact_mod_cast hs
  have hk : (k : ℝ) ≤ width s k := by exact_mod_cast k_le_width hs' k
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat,Nat.cast_pow]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs)) (packetScale_one _)))
  gcongr
  norm_num

end OAI.NumberTheory.ABC.DigitTransport
