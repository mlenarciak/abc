module

public import OAI.NumberTheory.ABC.HeightPrice.Offers
import all OAI.NumberTheory.ABC.HeightPrice.Offers
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import Mathlib.Tactic

/-!
A tilted estimate for the high part of a tensor power.
Based on OpenAI, openai/math 0a7d702, HeightPrice/Offers and Price/Height/Amp
(Apache-2.0). The soft maximum is retained through the binary expansion.
-/

public section
noncomputable section

namespace ABCHeight.Tilt

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] [Finite X]
variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}
variable {T U : X → K} {h p θ : ℝ}

/-- The factor on the cheap letter can be varied continuously.
The width may be zero. -/
theorem tilted {E Z : X → K} (n : ℕ) (θ : ℝ)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {q a b : ℝ} (hq : 0 ≤ q) (hE : H.val L E ≤ ↑a) (hZ : H.val L Z ≤ ↑b) :
    H.val (L.pow n) (high E Z n θ) ≤
      n • soft (Flat.width s) (fun d : Bool => (↑(cond d (b + q) a) : WithBot ℝ))
        + ↑(-(n * θ * q)) := by
  unfold high part
  refine (H.val_sum_le_soft hs ((L.supp_pow n).trans hL) _).trans ?_
  rw [nsmul_soft, ← soft_add_const]
  refine soft_mono (H.width_nonneg _ hs) (fun f => ?_)
  split
  · rename_i hf
    have hh : ∑ i, cond (f i) b a ≤
        (∑ i, cond (f i) (b + q) a) + -(n * θ * q) := by
      have he (d : Bool) : cond d (b + q) a = cond d b a + cond d (1:ℝ) 0 * q := by
        cases d <;> simp
      simp_rw [he]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hd := mul_le_mul_of_nonneg_right (not_lt.mp hf) hq
      unfold count at hd
      linarith only [hd]
    rw [← WithBot.coe_sum, ← WithBot.coe_add]
    refine le_trans ?_ (WithBot.coe_le_coe.mpr hh)
    rw [WithBot.coe_sum, Layout.pow, H.val_tpi]
    refine Finset.sum_le_sum (fun i _ => ?_)
    cases f i
    · exact hE
    · exact hZ
  · simp

/-- Binary soft maximum. -/
theorem binary {w x : ℝ} (hw : 0 < w) (a b : ℝ)
    (hu : exp (w⁻¹ * a) + exp (w⁻¹ * b) ≤ exp (w⁻¹ * x)) :
    soft w (fun d : Bool => (↑(cond d b a) : WithBot ℝ)) ≤ ↑x := by
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hw), ← expBot_le_expBot,
    expBot_soft hw.ne', scaleBot_coe, expBot_coe]
  simpa only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, scaleBot_coe, expBot_coe, add_comm]
    using hu

lemma factor_exp {w x : ℝ} (hw : 0 < w) (hx : 0 < x) (h : ℝ) :
    exp (w⁻¹ * (h + w * log x)) = exp (w⁻¹ * h) * x := by
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul, exp_add, exp_log hx]

theorem sub_bound (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s) {x : ℝ} (hx : 0 < x)
    (ht : H.val L T ≤ ↑h) (hu : H.val L U ≤ ↑(h + Flat.width s * log x)) :
    H.val L (T - U) ≤ ↑(h + Flat.width s * log (1+x)) := by
  have hsum : T - U = ∑ d : Bool, cond d (-U) T := by simp [sub_eq_add_neg, add_comm]
  rw [hsum]
  refine (H.val_sum_le_soft hs hL _).trans ((soft_mono hw.le ?_).trans
    (binary hw h (h + Flat.width s * log x) ?_))
  · intro d
    cases d
    · exact ht
    · simpa only [Bool.cond_true, ← neg_one_smul K U] using (fee_smul_le H L (-1) U).trans hu
  · rw [factor_exp hw hx, factor_exp hw (by positivity)]
    exact le_of_eq (by ring)

/-- The soft exponential of the price of the retained part is bounded
by the tilted generating function to the n-th power. -/
theorem cut_price (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hw : 0 < Flat.width s) {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t)
    (hT : H.val L T ≤ ↑h) (hU : H.val L U ≤ ↑(h + Flat.width s * log x))
    (n : ℕ) (θ : ℝ) :
    H.val (L.pow n) (cut T U n θ) ≤
     ↑((n:ℝ) * h - n * (Flat.width s * (θ * log t - log (1+(1+t)*x)))) := by
  let w := Flat.width s
  have ht' : 0 < t := by linarith
  have hf : 0 < 1+(1+t)*x := by positivity
  have hh := binary hw (h+w*log (1+x)) ((h+w*log x) + w*log t)
    (x := h+w*log (1+(1+t)*x)) (by
      rw [factor_exp hw (by positivity), factor_exp hw ht', factor_exp hw hx, factor_exp hw hf]
      exact le_of_eq (by ring))
  refine (tilted n θ hs hL (mul_nonneg hw.le (log_nonneg ht))
    (sub_bound hs hL hw hx hT hU) hU).trans ?_
  refine (add_le_add (nsmul_le_nsmul_right hh n) le_rfl).trans_eq ?_
  rw [← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_eq_coe, nsmul_eq_mul]
  dsimp [w]
  ring

end ABCHeight.Tilt
