module

public import ChannelCost
import all ChannelCost

/-! Explicit bounds on height at any admissible inverse accuracy. -/

public section
noncomputable section

namespace ABCHeight.Digits
open Real OAI.NumberTheory.ABC.DigitTransport

private lemma width_fit_bezout {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ)) (hw : 1 ≤ w) : 40 * s ≤ bezoutDigits s w := by
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hk : 40 * (s:ℝ) ≤ (bezoutDigits s w:ℝ) := by
    refine le_trans ?_ ((add_one_le_exp _).trans (Nat.le_ceil (exp (bezoutExponent s w))))
    have hb : 40 * (s:ℝ) ≤ (s:ℝ)^14 := by
      refine le_trans ?_ (pow_le_pow_right₀ hs1 (by decide : 2 ≤ 14))
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    unfold bezoutExponent
    have hg : (s:ℝ)^14 ≤ (s:ℝ)^14 * w^4 * packetScale s :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)).trans
        (le_mul_of_one_le_right (by positivity) (packetScale_one _))
    have := packetScale_pos s
    linarith only [hb,hg,show 0 ≤ (s:ℝ)^14*w^4*packetScale s by positivity,
      show 0 ≤ (s:ℝ)^13*w^4*packetScale s by positivity]
  exact_mod_cast hk

theorem bezout_upper {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ)) (hw : 1 ≤ w) :
    bezoutCost s w ≤ exp (exp (5435818000 * 10^15 * (s:ℝ)^14 * w^4 * packetScale s)) := by
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have h0 : 0 < (s:ℝ) := zero_lt_one.trans_le hs1
  refine (gap_bound hs (width_fit_bezout hs hw)).trans (exp_le_exp.mpr ?_)
  have hP := packetScale_pos s
  have hf : 10^32 * (s:ℝ)^51 ≤ exp ((s:ℝ)^2) := by
    calc
      _ ≤ (s:ℝ)^4 * (s:ℝ)^51 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by norm_num : (10:ℝ)^32 ≤ (10^10)^4).trans (pow_le_pow_left₀ (by norm_num) hs _)
      _ ≤ _ := by
        rw [←pow_add,←log_le_iff_le_exp (by positivity),log_pow]
        norm_num
        rw [sq]
        exact mul_le_mul (by linarith) (log_le_self h0.le) (log_nonneg hs1) h0.le
  have hd : (bezoutDigits s w:ℝ) ≤ exp (1 + bezoutExponent s w) := by
    rw [exp_add]
    exact (exple (show 0 ≤ bezoutExponent (s:ℝ) w by unfold bezoutExponent; positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le)
  refine (mul_le_mul hf (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2)
    (sq_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,←exp_add,exp_le_exp,Nat.cast_ofNat]
  unfold bezoutExponent
  have h := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ (s:ℝ)^13 * w^4 * packetScale s by positivity)
  have hg : (s:ℝ)^14 ≤ (s:ℝ)^14 * w^4 * packetScale s :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)).trans
      (le_mul_of_one_le_right (by positivity) (packetScale_one _))
  linarith only [h, pow_le_pow_right₀ hs1 (by decide : 2 ≤ 14), one_le_pow₀ (n:=14) hs1,hg]

theorem bezout_lower {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ)) (hw : 1 ≤ w) :
    exp (exp (5435817984 * 10^15 * (s:ℝ)^14 * w^4 * packetScale s)) ≤ bezoutCost s w := by
  let k := bezoutDigits s w
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hd : exp (bezoutExponent s w) ≤ (k:ℝ) := Nat.le_ceil _
  have h : exp (5435817984 * 10^15 * (s:ℝ)^14 * w^4 * packetScale s) ≤ (k:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hd 2)
    rw [←exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    unfold bezoutExponent
    have := packetScale_pos s
    linarith only [show 0 ≤ (s:ℝ)^14 * w^4 * packetScale s by positivity,
      show 0 ≤ (s:ℝ)^13 * w^4 * packetScale s by positivity]
  have hk : (k:ℝ) ≤ width s k := by
    exact_mod_cast k_le_width (by exact_mod_cast hs1 : 1 ≤ s) k
  have hx : exp ((k:ℝ)^2) ≤ (tests s k:ℝ) := by
    unfold tests
    refine le_trans (exp_le_exp.mpr ?_) (Nat.le_ceil _)
    rw [Nat.cast_pow]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1)) (packetScale_one _)))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hg := hx.trans (tests_le_gap hs1 k)
  exact (exp_le_exp.mpr h).trans (hg.trans
    (le_self_pow₀ ((one_le_exp (sq_nonneg _)).trans hg) (by decide)))

theorem bezout_range {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ)) (hw : 1 ≤ w) :
    exp (exp (1358954496 * 10^24 * (s:ℝ)^14 * w^4 * log s)) ≤ bezoutCost s w ∧
    bezoutCost s w ≤ exp (exp (1358954500 * 10^24 * (s:ℝ)^14 * w^4 * log s)) := by
  have a := bezout_lower hs hw
  have b := bezout_upper hs hw
  rw [packetScale_eq hs] at a b
  constructor
  · refine le_trans (le_of_eq ?_) a
    congr 2
    ring
  · refine b.trans (le_of_eq ?_)
    congr 2
    ring

#print axioms bezout_range
end ABCHeight.Digits
