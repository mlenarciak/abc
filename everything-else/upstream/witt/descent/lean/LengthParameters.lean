import LengthTail
import DegreeParameters

/-!
# Explicit terminal estimates

Each row reduces the unbounded length statement to one rational upper bound
on the initial average, and the two real recurrences in `offset`.
-/

open Real

namespace ABCHeight.Descent

theorem terminal_107 : 4.67746 ≤ log (107+1/2) := by
  have ht := log_lower (show (0:ℝ) < 107+1/2 by norm_num) (show (0:ℝ) < 108 by norm_num)
  have hl := log_108.1
  norm_num at ht hl ⊢
  linarith only [ht, hl]

theorem terminal_59 : 4.08592 ≤ log (59+1/2) := by
  have ht := log_lower (show (0:ℝ) < 59+1/2 by norm_num) (show (0:ℝ) < 60 by norm_num)
  have hl := log_60.1
  norm_num at ht hl ⊢
  linarith only [ht, hl]

theorem terminal_7 : 2.01490 ≤ log (7+1/2) := by
  rw [show (7:ℝ)+1/2 = 3*5/2 by norm_num, log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)]
  linarith only [log_three_gt_d9, log_five_gt_d9, log_two_lt_d9]

theorem terminal_13 : 2.60268 ≤ log (13+1/2) := by
  rw [show (13:ℝ)+1/2 = 3^3/2 by norm_num, log_div (by norm_num) (by norm_num), log_pow]
  push_cast
  linarith only [log_three_gt_d9, log_two_lt_d9]

theorem start_lower {A κ b x y : ℝ} (ha : 0 ≤ A) (hl : y ≤ log (x+1/2))
    (h : b ≤ 2*A * (y - 1 - κ)) :
    b ≤ ceiling A κ x := by
  unfold ceiling
  linarith only [h, mul_le_mul_of_nonneg_left hl ha]

/-- Index `n+1` is the final section. The offset holds for every longer sequence. -/
theorem offset {base n : ℕ} {S d : ℕ → ℝ} {A κ b ε : ℝ} (ha : 0 < A)
    (hb : b ≤ ceiling A κ base)
    (hn : base ≤ n) (he : 0 < ε) (hd : d (n+1) = 1/ε)
    (hs : S base ≤ b)
    (hu : ∀ i, base ≤ i → i ≤ n → d (i+1) ≤ S i + 2*A)
    (hr : ∀ i, base ≤ i → i < n →
      S (i+1) ≤ S i + (d (i+1) - S i) / ((i:ℝ)+1)) :
    1/(2*A*ε) + κ ≤ log ((n:ℝ)+1) := by
  have H : Tail S d base n A κ := ⟨hs.trans hb, hu, hr⟩
  exact H.length ha hn he hd

theorem prescribed_79 : 75.835 ≤ ceiling 9.15712 (-0.464) 107 :=
  start_lower (by norm_num) terminal_107 (by norm_num)

theorem prescribed_101 : 75.787 ≤ ceiling 9.15712 (-0.461) 107 :=
  start_lower (by norm_num) terminal_107 (by norm_num)

theorem counting_43 : 18.927 ≤ ceiling 2.98686 (-0.083) 59 :=
  start_lower (by norm_num) terminal_59 (by norm_num)

theorem counting_101 : 18.844 ≤ ceiling 2.98686 (-0.069) 59 :=
  start_lower (by norm_num) terminal_59 (by norm_num)

theorem square_prescribed : 37.796 ≤ ceiling 14.87261 (-0.256) 7 :=
  start_lower (by norm_num) terminal_7 (by norm_num)

theorem square_counting : 9.945 ≤ ceiling 4.41531 (-0.112) 7 :=
  start_lower (by norm_num) terminal_7 (by norm_num)

theorem quartic_prescribed : 48.204 ≤ ceiling 11.94561 (-0.415) 13 :=
  start_lower (by norm_num) terminal_13 (by norm_num)

theorem quartic_counting : 13.189 ≤ ceiling 3.66033 (-0.199) 13 :=
  start_lower (by norm_num) terminal_13 (by norm_num)

theorem cubic_prescribed : 42.572 ≤ ceiling 11.86633 (-0.192) 13 :=
  start_lower (by norm_num) terminal_13 (by norm_num)

theorem cubic_counting : 11.548 ≤ ceiling 3.62069 (0.007) 13 :=
  start_lower (by norm_num) terminal_13 (by norm_num)

end ABCHeight.Descent
