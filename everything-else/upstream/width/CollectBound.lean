module

public import PriceCollect
public import NormTilt
public import LogPrice
import all LogPrice
import all OAI.NumberTheory.ABC.HeightPrice.Offers
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic

/-!
A variational menu inequality with two free tilts and a free cutoff.
This adaptation retains the setup of OpenAI, openai/math 0a7d702,
HeightPrice/Menu and HeightPrice/Offers (Apache-2.0).
-/

public section
noncomputable section

namespace ABCHeight.Tilt.Collect

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] [NumberField K] [Finite X]
variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}
variable {T U : X → K} {h p ζ θ q t : ℝ}

omit [NumberField K] in
lemma cut_saving_collect (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : 0 < θ) (ht : 1 ≤ t) (hp : H.val L T = ↑h) {F : ℝ}
    (hF : log (1+t*exp (-F)) ≤ θ * log t) (hc : p + Flat.width s*F < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : X → K, H.val L U ≤ ↑p → ∀ n : ℕ,
      H.val (L.pow n) (cut T U n θ) ≤ ↑((n : ℝ)*h - n*δ) := by
  rcases (H.width_nonneg _ hs).eq_or_lt with hw | hw
  · rw [← hw, zero_mul, add_zero] at hc
    let g := h-p
    have hg : 0 < g := sub_pos.mpr hc
    refine ⟨θ*g, by positivity, fun U hU n => ?_⟩
    have he := fee_sub hs hL hp.le (hU.trans (WithBot.coe_le_coe.mpr hc.le))
    have ht' : toll s = 0 := by rw [toll, ← hw, zero_mul]
    rw [ht', add_zero] at he
    unfold cut
    refine (val_high n θ hs hL hg.le he ?_).trans_eq ?_
    · rwa [show h-g = p by unfold g; ring]
    · rw [ht', add_zero, mul_sub]
  · have ht' : 0 < t := by linarith
    let x := exp ((p-h)/Flat.width s)
    have hx : 0 < x := exp_pos _
    have hl : x < exp (-F) := by
      exact exp_lt_exp.mpr ((div_lt_iff₀ hw).mpr (by linarith only [hc]))
    have hh : p = h + Flat.width s * log x := by
      unfold x
      rw [log_exp, mul_div_cancel₀ _ hw.ne']
      ring
    have hgap : 0 < θ*log t - log (1+t*x) := sub_pos.mpr (lt_of_lt_of_le
      (log_lt_log (by positivity) (add_lt_add_right (mul_lt_mul_of_pos_left hl ht') 1)) hF)
    refine ⟨_, mul_pos hw hgap, fun U hU n => ?_⟩
    exact cut_price_collect hs hL hw hx ht hp.le
      (hU.trans (WithBot.coe_le_coe.mpr hh.le)) n _

def overhead (θ q : ℝ) : ℝ := θ*q + log (1 + exp (log 2-q))

lemma overhead_nonneg (hθ : 0 ≤ θ) (hq : 0 ≤ q) : 0 ≤ overhead θ q :=
  add_nonneg (mul_nonneg hθ hq) (log_nonneg (by linarith only [exp_pos (log 2-q)]))

def combined (v : Place K) (θ q a b : ℝ) : ℝ :=
  (1-θ)*a + θ*b + Gauge.arch v (overhead θ q)

theorem cut_norm_collect {v : Place K} {a b : ℝ}
    (hE : Bound v (T - U) a) (hT : Bound v T b)
    (hab : a ≤ b) (hq : 0 ≤ q) (n : ℕ) :
    Bound v (tpow T n - cut T U n θ) (n * combined v θ q a b) := by
  have he := tpow_split (T - U) U n θ
  rw [sub_add_cancel] at he
  rw [he, cut, add_sub_cancel_right]
  cases v with
  | fin v =>
    have hU : Bound (.fin v) U (a + (b - a)) := by
      have hh := hT.add (hE.neg.mono hab)
      rw [ga_fin] at hh
      simpa using hh
    rw [combined, ga_fin, add_zero, show (1 - θ) * a + θ * b = a + θ * (b - a) by ring]
    exact fin_low n θ v (sub_nonneg.mpr hab) hE hU
  | inf w =>
    have hU : archEu w U ≤ exp (a + (b - a + log 2)) := by
      have hh : archEu w (T + -(T - U)) ≤ archEu w T + archEu w (-(T - U)) := by
        simpa [add_comm] using archEu_sum_le w Finset.univ
          (fun d : Bool => cond d T (-(T - U)))
      have ht := hh.trans (add_le_add hT (hE.neg.mono hab))
      rw [show a + _ = b + log 2 by ring, exp_add, exp_log (by norm_num), mul_two]
      simpa using ht
    rw [combined, ga_inf]
    have hq' := add_nonneg (sub_nonneg.mpr hab) hq
    refine (low_bound n θ w hq' hE hU).trans_eq ?_
    rw [show b-a+log 2-(b-a+q) = log 2-q by ring, overhead]
    congr 1
    ring

#print axioms cut_saving_collect

end ABCHeight.Tilt.Collect
