module

public import CollectPrice
import all CollectPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic

/-! Exact entropy costs for the two tilted generating functions. -/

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

@[expose] def entropy (θ : ℝ) : ℝ :=
  -θ*log θ - (1-θ)*log (1-θ)

lemma price_tilt (hθ : 0 < θ) (hu : θ < 1) :
    ∃ t : ℝ, 1 ≤ t ∧ log (1+t*exp (-(entropy θ / θ))) = θ * log t := by
  let l := -log (1-θ)/θ
  have hp : 0 < 1-θ := by linarith
  have hl : 0 ≤ l := div_nonneg
      (neg_nonneg.mpr (log_nonpos hp.le (by linarith))) hθ.le
  refine ⟨exp l, one_le_exp_iff.mpr hl, ?_⟩
  have he : l + -(entropy θ / θ) = log θ - log (1-θ) := by
    unfold l entropy
    field_simp
    ring
  have hv : θ*l = -log (1-θ) := mul_div_cancel₀ _ hθ.ne'
  rw [← exp_add, he, exp_sub, exp_log hθ, exp_log hp, log_exp, hv,
    show 1+θ/(1-θ) = (1-θ)⁻¹ by field_simp; ring, log_inv]

lemma norm_tilt (hθ : 0 < θ) (hu : θ ≤ 2/3) :
    ∃ q : ℝ, 0 ≤ q ∧ overhead θ q = entropy θ + θ*log 2 := by
  have hp : 0 < 1-θ := by linarith
  refine ⟨log (2*(1-θ)/θ), log_nonneg ((le_div_iff₀ hθ).mpr (by linarith)), ?_⟩
  rw [overhead, exp_sub, exp_log (by norm_num), exp_log (by positivity),
    show 1 + 2 / (2*(1-θ)/θ) = (1-θ)⁻¹ by field_simp; ring,
    log_inv, log_div (by positivity) hθ.ne', log_mul (by norm_num) hp.ne', entropy]
  ring

/-- Two entropy costs, exact at the level of the generating functions. -/
theorem entropy_bound (ho : ArchOnly H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {a : Place K → ℝ} {b : ℝ} (ha : Gauge.Light a)
    (hT : ∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v b))
    (hy : ∀ v : Place K, ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T-Y) x) ≤ exp (a v))
    (hθ : 0 < θ) (hu : θ ≤ 2/3)
    (hμ : (1-θ)*Gauge.mean a + θ*b + log (Nat.card X)/2 + entropy θ + θ*log 2 < 0) :
    H.val L T ≤ ↑(p + Flat.width s*(entropy θ/θ)) := by
  obtain ⟨t,ht,he⟩ := price_tilt hθ (by linarith)
  obtain ⟨q,hq,hb⟩ := norm_tilt hθ hu
  exact variational ho hs hL ha hT hy hθ (by linarith) hq ht (by linarith only [hμ,hb]) he.le

#print axioms entropy_bound

end ABCHeight.Tilt.Collect
