import JointABC
import OAI.NumberTheory.ABC.Rational.Deduction
import MixedTower
import WeightedOddRadical

/-! All primitive positive sums and the weighted quartic consequence. -/

namespace ABCHeight.Joint

open ABCHeight.Shift

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

noncomputable def clock (t : ℝ) : ℝ := t + 27868/10000

theorem clock_pos {t : ℝ} (ht : 23 ≤ t) : 0 < clock t := by unfold clock; linarith

private theorem jet_master_cost {t : ℝ} (ht : 23 ≤ t) :
    326250 * (clock t)^2 ≤ master t := by
  have ht0 : 0 < t := by linarith
  have h := Real.pow_div_factorial_le_exp t ht0.le 17
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23) ht 15
  have h₁ : (326250:ℝ)*2*355687428096000 ≤ t^15 := by linarith only [hl]
  have hc : (clock t)^2 ≤ 2*t^2 := by
    have hu : clock t ≤ 5/4*t := by unfold clock; linarith
    linarith only [pow_le_pow_left₀ (clock_pos ht).le hu 2, sq_nonneg t]
  have h₂ : 326250*(clock t)^2 ≤ t^17/355687428096000 := by
    linarith only [hc, mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
  norm_num [Nat.factorial] at h
  exact h₂.trans (h.trans ((Real.le_log_iff_exp_le (master_pos t)).mp (master_log t)))


theorem jet_limits {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.36)) :
    100 ≤ 1200/η^2 ∧ 1200/η^2 ≤ (master t:ℝ) := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hη.le hη' 2]
  · have hg : 2.56 ≤ η*clock t := by unfold clock; linarith only [h,hη]
    refine le_trans ?_ (jet_master_cost ht)
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hg 2]

theorem jet_budget {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.36)) :
    (2.56 + 1.28*η)/length (master t) + 58/(1200/η^2) ≤ η := by
  have ht0 := clock_pos ht
  have hc : clock t ≤ length (master t) := add_le_add (master_log t) le_rfl
  apply (add_le_add (div_le_div_of_nonneg_left (by positivity) ht0 hc :
    (2.56 + 1.28*η)/length (master t) ≤ _) le_rfl).trans
  field_simp
  unfold clock
  have hpos : 0 ≤ 1200 - 58*η := by linarith only [hη']
  linarith only [mul_le_mul_of_nonneg_left h hpos,mul_le_mul_of_nonneg_left hη' hη.le,hη]

theorem mixed_main (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.36))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : mixedCost (master t) (1200/η^2) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) := by
  obtain ⟨hl,hu'⟩ := jet_limits ht hη hη' h
  have h₁ := improved_mixed shared (master_ge t) hl hu' ha hb hadd cop hH
  have h₂ := mul_le_mul_of_nonneg_right (jet_budget ht hη hη' h) (log_natCast_nonneg c)
  have h₃ : 0 < 1-1.28/length (master t) := by
    have hu := length_lo (master_ge t)
    rw [sub_pos,div_lt_iff₀ (by linarith)]
    linarith
  apply lt_of_mul_lt_mul_left _ h₃.le
  unfold length at *
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]


theorem mixed_tower (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {t η : ℝ} {m : ℕ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.36)) (hm : 1 ≤ m)
    (hj : 23 * max (23026/1000) t + 4 * log (1200/η^2) +
      log (max (23026/1000) t + 1/10000) + 66.10 ≤ (50:ℝ)*m*log 2)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) : (1-η)*log c < log (radical (a*b*c)) := by
  have hw : 1 ≤ 1200/η^2 := by linarith only [(jet_limits ht hη hη' h).1]
  exact mixed_main shared ht hη hη' h ha hb hadd cop ((mixed_master ht hw hm hj).trans hH)

#print axioms mixed_main
#print axioms mixed_tower

end ABCHeight.Joint
