module

public import CollectPrice
import all CollectPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Uniform numerical specialization of the two generating functions. -/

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

@[expose] def split (ζ : ℝ) : ℝ := 17*ζ/(400+20*ζ)

lemma split_pos (hz : 0 < ζ) : 0 < split ζ := by unfold split; positivity

lemma split_le (hz : 0 < ζ) (hu : ζ ≤ 1) : split ζ ≤ 17/420 := by
  unfold split
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma norm_margin (hz : 0 < ζ) (hu : ζ ≤ 1) : overhead (split ζ) (log 50) < 1/5 := by
  have he : log 50 ≤ 98/25 := by
    refine (log_le_iff_le_exp (by norm_num)).mpr
      (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [overhead,exp_sub,exp_log (by norm_num),exp_log (by norm_num)]
  linarith only [mul_le_mul (split_le hz hu) he (log_nonneg (by norm_num : (1:ℝ) ≤ 50))
    (by norm_num), log_le_sub_one_of_pos (by positivity : 0 < (1:ℝ)+2/50)]

lemma price_margin (hz : 0 < ζ) (hu : ζ ≤ 1) :
    log (1+exp 1*exp (-log ((64+2*ζ)/ζ))) ≤ split ζ * log (exp 1) := by
  rw [log_exp, mul_one, exp_neg, exp_log (by positivity), inv_div]
  refine (log_le_iff_le_exp (by positivity)).mpr
      (le_trans ?_ (Real.quadratic_le_exp_of_nonneg (split_pos hz).le))
  have he : exp 1 ≤ 27183/10000 := by linarith only [Real.exp_one_lt_d9]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ ζ/(64+2*ζ)))).trans ?_
  unfold split
  field_simp
  nlinarith only [hz, mul_le_mul_of_nonneg_left hu hz.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg ζ)]

def Menu64 (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + Flat.width s * log ((64+2*ζ)/ζ))

theorem menu64 (ho : ArchOnly H) : Menu64 H := by
  intro X _ s L T ζ h p a hs hL hz hu hh hc ha hm hT hy
  have hs' : split ζ ≤ 1 := (split_le hz hu).trans (by norm_num)
  refine variational ho hs hL ha hT hy (split_pos hz) hs' (log_nonneg (by norm_num :
    (1:ℝ) ≤ 50)) (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)) ?_ (price_margin hz hu)
  have he : split ζ * (10*h+ζ*h/2) = 17/40*(ζ*h) := by
    unfold split
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hs'), he, hh, hc,
    norm_margin hz hu]

#print axioms menu64

end ABCHeight.Tilt.Collect
