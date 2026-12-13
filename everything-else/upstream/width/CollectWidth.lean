module

public import CollectProduct
public import SharpWidth
public import LogarithmicOrder
import all CollectMenu
import all CollectPrice
import Mathlib.Tactic

/-! The improved upper and existing lower bound for one common price. -/

public section
noncomputable section

namespace ABCHeight.Tilt.Collect

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.HeightPrice
open ABCHeight.Tilt.Sphere
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {P : ColdPrice K}

theorem wire_upper (hp : Menu64 P) (A B : Plane) (ζ : ℝ) :
    OnWire P A B ζ (dist A B * log ((64+2*ζ)/ζ)) := by
  intro I _ T h a hz hu hh hs ha hmean hT hY
  unfold Menu64 at hp
  have hc := hp (L := Layout.wire A B I) (T := T) (p := 0)
    (Finset.insert_nonempty A {B}) (wire_sites A B)
    hz hu hh hs ha hmean hT (by simpa using hY)
  rwa [Flat.Cap.width_pair, zero_add] at hc

theorem sites_upper {I : Type} [Fintype I] (hp : Menu64 P) (f : Option I → Plane) (ζ : ℝ) :
    OnSites P f ζ (Flat.width (Finset.univ.image f) * log ((64+2*ζ)/ζ)) := by
  intro N T h a hz hu hh hs ha hmean hT hY
  unfold Menu64 at hp
  have hc := hp (L := Layout.shared f (Fin (N+1))) (T := T) (p := 0)
    (Finset.univ_nonempty.image f) (shared_support f _)
    hz hu hh hs ha hmean hT (by simpa using hY)
  rwa [zero_add] at hc

theorem collected_width (K : Type) [Field K] [NumberField K] :
    ∃ P : ColdPrice K, EntropyMenu P ∧ Menu64 P ∧ P.ProductFormulaAt (.id K) ∧
      (∀ A B : Plane, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
        OnWire P A B ζ (dist A B * log ((64+2*ζ)/ζ)) ∧
        ∀ L : ℝ, OnWire P A B ζ L → dist A B * log (20/ζ) ≤ L) ∧
      (∀ (I : Type) [Fintype I] (f : Option I → Plane) (ζ : ℝ), 0 < ζ → ζ ≤ 1 →
        OnSites P f ζ (Flat.width (Finset.univ.image f) * log ((64+2*ζ)/ζ)) ∧
        ∀ L : ℝ, OnSites P f ζ L →
          Flat.width (Finset.univ.image f) *
            log (⌊20/(Fintype.card I*ζ)⌋₊+ (1:ℝ)) ≤ L) := by
  obtain ⟨P,he,hp,_,_,hf⟩ := collected_price K
  exact ⟨P,he,hp,hf,fun A B ζ hz hu =>
    ⟨wire_upper hp A B ζ, fun L h => logarithm_needed h hz hu⟩,
    fun I _ f ζ hz hu =>
      ⟨sites_upper hp f ζ, fun L h => on_sites_floor h hz hu⟩⟩

#print axioms collected_width

end ABCHeight.Tilt.Collect
