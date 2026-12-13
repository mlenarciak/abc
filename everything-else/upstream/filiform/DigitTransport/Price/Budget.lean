module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Params
public import DigitTransport.Cost.MarkedSpec
import DigitTransport.Bounds
import DigitTransport.Primes
import DigitTransport.Cost.FinalNumbers
import OAI.NumberTheory.Transcendence.Arith.Scl
import DigitTransport.ScaleLogs

namespace OAI.NumberTheory.ABC.DigitTransport.Price
open ABC
open Real (log)

variable (p : Params)

private lemma tests_dominate : p.σ.mstar ≤ tests p.s p.k := by
  have hp := packetScale_pos p.s
  have hb : p.σ.B ≤ 16000000000000000000000000 * (p.s:ℝ)^43 * packetScale p.s := by
    change 589824000000000000 * (p.s:ℝ)^13 * p.W^3 * packetScale p.s ≤ _
    rw [show (p.s:ℝ)^43=(p.s:ℝ)^40*(p.s:ℝ)^3 by ring, ← mul_assoc (16000000000000000000000000:ℝ)]
    have := p.W_pos
    have := p.one_le_s
    gcongr <;> first | exact p.W_hi | norm_num
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private lemma gap_holds : p.σ.separation ≤ gap p.s p.k := by
  unfold Scale.separation gap
  have := p.s_pos
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tests_dominate p)) (by norm_num))
      (one_div_nonneg.mpr p.s_pos.le))

/-- The jump scale itself, not merely its logarithm, fits. -/
private lemma mstar : p.σ.mstar ≤ p.X^5 :=
  (Nat.cast_le.mpr (tests_dominate p)).trans ((tests_le_gap p.one_le_s p.k).trans p.X_lo)

/-- Enough separation between cheap labels and target. -/
public lemma height_gap (ℓ : p.primes) :
    p.σ.separation * p.height (some ℓ) ≤ p.height none := by
  rw [Params.height, Params.height,p.H_eq,show (1000:ℕ) = 5 + 995 from rfl, pow_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((gap_holds p).trans p.X_lo)
    (pow_nonneg p.X_pos.le _)) p.T_pos.le

private lemma threshold : Cost.threshold p.σ ≤ p.X ^ 300 := by
  scl unfold [Cost.threshold, Cost.intercept, Scale.B, Scale.cmask, Scale.zeta]
    only [p.bounds, mstar p, p.σ.mstar_pos, p.σ.log_N_le, p.σ.N_pos, packetScale_one p.σ.S,packetScale_le p.σ.hS]

/-- Layout dimensions meet the marked tensor height criterion. -/
public lemma tall_height (r c d : ℕ) (hr : log r ≤ p.X ^ 5) (hc : log c ≤ p.X ^ 5)
    (hd : log d ≤ p.H ^ 3) (i : p.Label) :
    Cost.threshold p.σ * (1 + log r + log c + log d) ≤ p.height i := by
  have lo : p.T * p.X ^ 995 ≤ p.height i := by
    cases i
    · rw [Params.height]
      scl only [p.bounds]
    · exact le_rfl
  scl only [p.bounds, threshold p, lo, hr, hc, hd,
    Real.log_natCast_nonneg r, Real.log_natCast_nonneg c, Real.log_natCast_nonneg d]

open OAI.NumberTheory.Transcendence.Tensor

/-- Enough primes for the price transfer. -/
public lemma transfer_cost_le_card_primes :
    (1 + (Flat.width p.σ.scene.sites + 1) * 300 / (1 / (2 * p.σ.mstar))) *
      (10 * p.height none) ≤ p.primes.card := by
  rw [Params.height]
  scl only [p.bounds, mstar p, p.σ.mstar_pos, Cost.Final.width p.σ, p.primes_card]

end OAI.NumberTheory.ABC.DigitTransport.Price
