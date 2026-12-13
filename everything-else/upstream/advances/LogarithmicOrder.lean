module

public import LogProduct
import all LogPrice
public import PriceStairs
import Mathlib.Tactic

/-! A logarithmic price cost is both sufficient and necessary. -/

public section
noncomputable section
namespace ABCHeight.Tilt

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.HeightPrice
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {P : ColdPrice K}

theorem on_wire_upper (hp : LogMenu P) (A B : Plane) (ζ : ℝ) :
    OnWire P A B ζ (dist A B * log (90/ζ)) := by
  intro I _ T h a hz hu hh hs ha hmean hT hY
  unfold LogMenu at hp
  have hc := hp (L := Layout.wire A B I) (T := T) (p := 0)
    (Finset.insert_nonempty A {B}) (wire_sites A B)
    hz hu hh hs ha hmean hT (by simpa using hY)
  rwa [Flat.Cap.width_pair, zero_add] at hc

/-- The gap between the universal lower and upper costs at two sites
is at most their distance times the absolute constant log(9/2). -/
theorem logarithm_order (K : Type) [Field K] [NumberField K] :
    ∃ P : ColdPrice K, LogMenu P ∧ P.ProductFormulaAt (.id K) ∧
      ∀ A B : Plane, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        OnWire P A B ζ (dist A B * log (90/ζ)) ∧
        ∀ L : ℝ, OnWire P A B ζ L → dist A B * log (20/ζ) ≤ L := by
  obtain ⟨P,hp,_,hf⟩ := logarithmic_price K
  exact ⟨P,hp,hf,fun A B ζ hz hu =>
    ⟨on_wire_upper hp A B ζ, fun L h => logarithm_needed h hz hu⟩⟩

#print axioms logarithm_order
end ABCHeight.Tilt
