module

public import SeparateNorm
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import all CollectBound
import all OAI.NumberTheory.ABC.HeightPrice.Offers
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ABC.HeightPrice.Height
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic

/-!
Sharp entropy applied to the global log-positive hypotheses of the written
placewise-choice theorem. We allow arbitrary local choices with light bounds.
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
variable {T U : X → K} {a b θ p σ h : ℝ}

lemma entropy_le_log₂ (θ : ℝ) : entropy θ ≤ log 2 := by
  convert Real.binEntropy_le_log_two (p := θ) using 1
  simp only [entropy, binEntropy, log_inv]
  ring

lemma entropy_cost (hθ : 0 < θ) (hu : θ < 1) :
    entropy θ / θ ≤ log (exp 1 / θ) := by
  have ht := sub_pos.mpr hu
  have hb := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at hb
  have hc := mul_le_mul_of_nonneg_left hb ht.le
  rw [mul_sub, mul_inv_cancel₀ ht.ne'] at hc
  rw [div_le_iff₀ hθ, log_div (exp_pos _).ne' hθ.ne', log_exp, entropy]
  linarith

@[expose] def alpha (σ : ℝ) := σ / (2 * (σ + 20))

/-- The two log-positive bounds of the written proposition allow the entropy
loss with the same alpha over any number field. -/
theorem choice_entropy (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {A C : Place K → ℝ} (hA : Gauge.Light A) (hC : Gauge.Light C)
    (hc : ∀ v, 0 ≤ C v)
    (hy : ∀ v : Place K, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T-Y) (A v) ∧ Bound v Y (C v))
    (hσ : 0 < σ) (hh : 2*log 2 < σ*h)
    (hE : mean A ≤ -σ*h) (hE' : mean (fun v => max (A v) 0) ≤ 10*h)
    (hY : mean C ≤ 10*h) :
    H.val L T ≤ ↑(p + Flat.width s*(entropy (alpha σ) / alpha σ)) := by
  let θ := alpha σ
  have hθ : 0 < θ := by unfold θ alpha; positivity
  have hu : θ ≤ 1/2 := by
    unfold θ alpha
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hb := (hA.max light_zero).hasMean.add hC.hasMean
  refine separate ho hs hL hA hb.1
    (fun v => (le_max_left _ _).trans (le_add_of_nonneg_right (hc v))) ?_ hθ hu ?_
  · intro v
    obtain ⟨Y,hY',hE'',hC'⟩ := hy v
    exact ⟨Y,hY',hE'',hC'.mono (le_add_of_nonneg_left (le_max_right _ _))⟩
  · rw [hb.eq]
    have he : θ * (σ * h + 20*h) = σ*h/2 := by
      unfold θ alpha
      field_simp
    have hl := entropy_le_log₂ θ
    linarith only [mul_le_mul_of_nonneg_left hE (show 0 ≤ 1-θ by linarith),
      mul_le_mul_of_nonneg_left (add_le_add hE' hY) hθ.le, he, hh, hl]

lemma entropy_strict (hθ : 0 < θ) (hu : θ < 1) :
    entropy θ / θ < log (3 / ((2 : ℝ)^θ - 1)) := by
  refine lt_of_le_of_lt (entropy_cost hθ hu) (Real.log_lt_log (by positivity) ?_)
  have hp := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hθ
  have hh := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) hθ.le hu.le
  norm_num at hh
  rw [div_lt_div_iff₀ hθ (sub_pos.mpr hp)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (show (2:ℝ)^θ - 1 ≤ θ by linarith)
      (Real.exp_pos 1).le) (mul_lt_mul_of_pos_right Real.exp_one_lt_three hθ)

#print axioms choice_entropy
#print axioms entropy_strict

end ABCHeight.Tilt.Collect
