module

public import WrittenChoice
import OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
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

/-- Log Euclidean norm at infinity and log supremum norm at finite places.
The real logarithm of zero is zero in Lean, also suitable for log-positive. -/
@[expose] def localLog (v : Place K) (U : X → K) : ℝ :=
  match v with
  | .fin u => log (Gauge.sup (Place.fin u) U)
  | .inf w => log (archEu w U)

theorem local_bound (v : Place K) (U : X → K) : Bound v U (localLog v U) := by
  cases v with
  | fin u =>
    intro i
    exact (Gauge.le_sup (Place.fin u) U i).trans (Real.le_exp_log _)
  | inf w => exact Real.le_exp_log _

theorem finite_light {I : Type} [Finite I]
    (V : I → X → K) (pick : Place K → I) :
    Gauge.Light (fun v => localLog v (V (pick v))) := by
  rw [Gauge.light_iff_eventually, Place.eventually_iff_fin]
  have hw (i : I) := (Gauge.good_sup (P := Place K) (K := K)).light_log (V i)
  apply Filter.Eventually.mono (Filter.eventually_all.mpr
    (fun i => Place.eventually_iff_fin.mp (Gauge.light_iff_eventually.mp (hw i))))
  intro u hu
  exact hu (pick (Place.fin u))

/-- In particular this holds on every finite list covered by Proposition 9.3.
One can bound the prices just for the locally chosen approximants. -/
theorem finite_choice (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {I : Type} [Finite I] (Y : I → X → K) (pick : Place K → I)
    (hp : ∀ v, H.val L (Y (pick v)) ≤ ↑p)
    (hσ : 0 < σ) (hh : 2*log 2 < σ*h)
    (hE : mean (fun v => localLog v (T - Y (pick v))) ≤ -σ*h)
    (hE' : mean (fun v => max (localLog v (T - Y (pick v))) 0) ≤ 10*h)
    (hY : mean (fun v => max (localLog v (Y (pick v))) 0) ≤ 10*h) :
    H.val L T ≤ ↑(p + Flat.width s*(entropy (alpha σ) / alpha σ)) ∧
    entropy (alpha σ) / alpha σ < log (3 / ((2 : ℝ)^(alpha σ) - 1)) := by
  constructor
  · exact choice_entropy ho hs hL (finite_light (fun i => T-Y i) pick)
      ((finite_light Y pick).max light_zero)
      (fun _ => le_max_right _ _)
      (fun v => ⟨Y (pick v), hp v, local_bound _ _, (local_bound _ _).mono (le_max_left _ _)⟩)
      hσ hh hE hE' hY
  · apply entropy_strict
    · unfold alpha
      positivity
    · unfold alpha
      rw [div_lt_iff₀ (by positivity)]
      linarith

#print axioms finite_choice

end ABCHeight.Tilt.Collect
