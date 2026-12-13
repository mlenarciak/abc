import BezoutCertified
import OAI.NumberTheory.ABC.Rational.Deduction
import BezoutTower
import WeightedOddRadical

/-! All primitive positive sums and the weighted quartic consequence. -/

namespace ABCHeight.Joint

open ABCHeight.Shift

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

noncomputable def bezoutClock (t : ℝ) : ℝ := t + 27868/10000

theorem bezoutClock_pos {t : ℝ} (ht : 23 ≤ t) : 0 < bezoutClock t := by unfold bezoutClock; linarith

private theorem bezout_master_cost {t : ℝ} (ht : 23 ≤ t) :
    326250 * (bezoutClock t)^2 ≤ master t := by
  have ht0 : 0 < t := by linarith
  have h := Real.pow_div_factorial_le_exp t ht0.le 17
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23) ht 15
  have h₁ : (326250:ℝ)*2*355687428096000 ≤ t^15 := by linarith only [hl]
  have hc : (bezoutClock t)^2 ≤ 2*t^2 := by
    have hu : bezoutClock t ≤ 5/4*t := by unfold bezoutClock; linarith
    linarith only [pow_le_pow_left₀ (bezoutClock_pos ht).le hu 2, sq_nonneg t]
  have h₂ : 326250*(bezoutClock t)^2 ≤ t^17/355687428096000 := by
    linarith only [hc, mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
  norm_num [Nat.factorial] at h
  exact h₂.trans (h.trans ((Real.le_log_iff_exp_le (master_pos t)).mp (master_log t)))


theorem expanded_limits {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.299)) :
    100 ≤ (20/3)/η^2 ∧ 115*((20/3)/η^2) ≤ (master t:ℝ) := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ hη.le hη' 2]
  · have hg : 2.56 ≤ η*bezoutClock t := by unfold bezoutClock; linarith only [h,hη]
    refine le_trans ?_ (bezout_master_cost ht)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hg 2]

theorem expanded_budget {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.299)) :
    (2.56 + 1.28*η)/length (master t) + 58/((2300/3)/η^2) ≤ η := by
  have ht0 := bezoutClock_pos ht
  have hc : bezoutClock t ≤ length (master t) := add_le_add (master_log t) le_rfl
  apply (add_le_add (div_le_div_of_nonneg_left (by positivity) ht0 hc :
    (2.56 + 1.28*η)/length (master t) ≤ _) le_rfl).trans
  field_simp
  unfold bezoutClock
  have hpos : 0 ≤ 2300/3 - 58*η := by linarith only [hη']
  linarith only [mul_le_mul_of_nonneg_left h hpos,mul_le_mul_of_nonneg_left hη' hη.le,hη]

theorem expanded_main {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.299))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : bezoutCost (master t) ((20/3)/η^2) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) := by
  obtain ⟨hl,hu'⟩ := expanded_limits ht hη hη' h
  have hu : (20/3)/η^2 ≤ (master t:ℝ) := by linarith only [hl,hu']
  have h₁ := Certified.improved_bezout (master_ge t) hl hu ha hb hadd cop hH
  rw [min_eq_left hu', ← mul_div_assoc 115 (20/3),
      show (115:ℝ)*(20/3) = 2300/3 by norm_num] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (expanded_budget ht hη hη' h) (log_natCast_nonneg c)
  have h₃ : 0 < 1-1.28/length (master t) := by
    have hu := length_lo (master_ge t)
    rw [sub_pos,div_lt_iff₀ (by linarith)]
    linarith
  apply lt_of_mul_lt_mul_left _ h₃.le
  unfold length at *
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]


theorem expanded_tower {t η : ℝ} {m : ℕ} (ht : 23 ≤ t) (hη : 0 < η) (hη' : η ≤ 1/8)
    (h : 2.56 ≤ η*(t+1.299)) (hm : 1 ≤ m)
    (hj : 14 * max (23026/1000) t + 4 * log ((20/3)/η^2) +
      log (max (23026/1000) t + 1/10000) + 75.59 ≤ (50:ℝ)*m*log 2)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : (tower m:ℝ) ≤ log c) : (1-η)*log c < log (radical (a*b*c)) := by
  have hw : 1 ≤ (20/3)/η^2 := by linarith only [(expanded_limits ht hη hη' h).1]
  exact expanded_main ht hη hη' h ha hb hadd cop ((bezout_master ht hw hm hj).trans hH)

#print axioms expanded_main
#print axioms expanded_tower

end ABCHeight.Joint
