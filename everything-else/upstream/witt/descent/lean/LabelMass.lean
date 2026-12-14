import PositiveParts

/-!
# Discrete probabilities for a prescribed maximal mass

Read the labels in order and assign mass `t` until the last occupied label.
All tail sums are positive parts of affine functions.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent

def rest (t : ℝ) (i : ℕ) := part (1 - i*t)

def prob (t : ℝ) (i : ℕ) := rest t i - rest t (i+1)

def atLeast (k i : ℕ) : ℝ := if k ≤ i then 1 else 0

variable {N k : ℕ} {t : ℝ}

theorem prob_interval (ht : 0 ≤ t) (i : ℕ) : 0 ≤ prob t i ∧ prob t i ≤ t := by
  unfold prob rest part
  rw [Nat.cast_succ]
  constructor
  · exact sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [ht, le_max_left (0:ℝ) (1-((i:ℝ)+1)*t)])
    (by linarith only [le_max_right (0:ℝ) (1-((i:ℝ)+1)*t)])

theorem prob_first (ht : t ≤ 1) : prob t 0 = t := by
  unfold prob rest part
  norm_num
  rw [max_eq_right (by linarith : 0 ≤ 1-t)]
  ring

theorem prob_step (t : ℝ) (k i : ℕ) :
    prob t i * atLeast k i = rest t (max i k) - rest t (max (i+1) k) := by
  by_cases hk : k ≤ i
  · rw [atLeast, ite_eq_left hk, mul_one, max_eq_left hk,
      max_eq_left (show k ≤ i+1 by omega)]
    rfl
  rw [atLeast, ite_eq_right hk, mul_zero, max_eq_right (by omega : i ≤ k),
    max_eq_right (by omega : i+1 ≤ k), sub_self]

theorem prob_tail (ht : 0 ≤ t) (hn : 1 ≤ N*t) (k : ℕ) :
    ∑ i ∈ range N, prob t i * atLeast k i = rest t k := by
  let f (i : ℕ) := rest t (max i k)
  have he : f N = 0 := by
    have hu : (N:ℝ) ≤ ((max N k:ℕ):ℝ) := by exact_mod_cast le_max_left N k
    unfold f rest part
    exact max_eq_left (by linarith only [hn, mul_le_mul_of_nonneg_right hu ht])
  simp_rw [prob_step]
  rw [sum_range_sub' f, he, sub_zero]
  simp [f]

theorem prob_total (ht : 0 ≤ t) (hn : 1 ≤ N*t) :
    ∑ i ∈ range N, prob t i = 1 := by
  simpa [atLeast, rest, part] using prob_tail ht hn 0

end ABCHeight.Descent
