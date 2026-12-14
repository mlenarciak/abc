import UniformLength

/-!
# Table-free applications to two sets of local conditions

The starting bounds and the profile inequalities are hypotheses.
Each conclusion holds at every final index `n+1` from three onward.
-/

open Real

namespace ABCHeight.Descent

theorem terminal_2 : 0.91629 ≤ log (2+1/2) := by
  rw [show (2:ℝ)+1/2 = 5/2 by norm_num, log_div (by norm_num) (by norm_num)]
  linarith only [log_five_gt_d9, log_two_lt_d9]

variable {F : ℕ → ℝ → Prop} {S d : ℕ → ℝ} {n : ℕ} {ε : ℝ}

theorem Energy.prescribed (H : Energy F S d n 15 ε) (hn : 2 ≤ n) (he : 0 < ε)
    (small : ∀ i ≤ 106, ∀ L, F i L → L ≤ 8.661451*i + 17.322902)
    (step : ∀ i > 106, PrefixStep F i 106 (1/108) 8.661451 17.322902 (3/2)) :
    1/(18.31424*ε) - 1.849 ≤ log ((n:ℝ)+1) := by
  have p : Parameters 106 (1/108) 8.661451 17.322902 (3/2) 9.15712 17.322902 :=
    parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      log_108.2 log_108.1 (by norm_num) (by norm_num)
  have hc : 15 + 17.322902 ≤ ceiling 9.15712 (-1.849) 2 :=
    start_lower (by norm_num) terminal_2 (by norm_num)
  have ht := H.prefix_length hn he p (by norm_num) (by norm_num) hc small step
  norm_num at ht ⊢
  linarith only [ht]

theorem Energy.counting (H : Energy F S d n (15/4) ε) (hn : 2 ≤ n) (he : 0 < ε)
    (small : ∀ i ≤ 58, ∀ L, F i L → L ≤ 2.727001*i + 5.454002)
    (step : ∀ i > 58, PrefixStep F i 58 (1/60) 2.727001 5.454002 (3/8)) :
    1/(5.97372*ε) - 1.625 ≤ log ((n:ℝ)+1) := by
  have p : Parameters 58 (1/60) 2.727001 5.454002 (3/8) 2.98686 5.454002 :=
    parameters_of_log_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      log_60.2 log_60.1 (by norm_num) (by norm_num)
  have hc : 15/4 + 5.454002 ≤ ceiling 2.98686 (-1.625) 2 :=
    start_lower (by norm_num) terminal_2 (by norm_num)
  have ht := H.prefix_length hn he p (by norm_num) (by norm_num) hc small step
  norm_num at ht ⊢
  linarith only [ht]

end ABCHeight.Descent
