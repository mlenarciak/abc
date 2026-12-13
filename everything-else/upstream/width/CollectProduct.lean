module

public import CollectMenu
public import CollectEntropy
public import OAI.NumberTheory.ABC.HeightPrice.Spec
import all OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ABC.HeightPrice.Menu
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import Mathlib.Analysis.Complex.IsIntegral

/-!
Collected menu with the same product formula over every number field.
The descent is OpenAI's construction at commit 0a7d702, HeightPrice/Close,
Apache-2.0. We add the stronger price inequality for this very functional.
-/

namespace ABCHeight.Tilt.Collect

open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

open Real

/-- Entropy test without a menu-size hypothesis or a small-parameter cutoff. -/
@[expose] public def EntropyMenu {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {b p θ : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s → Gauge.Light a →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v b)) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T-Y) x) ≤ exp (a v)) →
    0 < θ → θ ≤ 2/3 →
    (1-θ)*Gauge.mean a + θ*b + log (Nat.card X)/2 + entropy θ + θ*log 2 < 0 →
    H.val L T ≤ ↑(p + Flat.width s*(entropy θ/θ))

open IntermediateField in
public theorem collected_price :
    ∀ (K : Type) [Field K] [NumberField K],
      ∃ H : ColdPrice K, EntropyMenu H ∧ Menu64 H ∧ LogMenu H ∧ Menu H ∧ H.ProductFormulaAt (RingHom.id K) := by
  intro K _ _
  -- Embed, then adjoin i.
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := f.fieldRange
  let G := ℚ⟮Complex.I⟯
  let B := F ⊔ G
  have : FiniteDimensional ℚ F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ G := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let C := B.toSubfield
  have : NumberField C := show NumberField B from .mk
  have hI : Complex.I ∈ C :=
    (show G ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let i : K →+* C :=
    ((inclusion (show F ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom
  -- All estimates and the product formula for one price.
  obtain ⟨H, ha, htp⟩ := exists_of_heightObstruction heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height ha) htp
  have hr : ArchOnly (H.restrict i) := arch_restrict i ha
  refine ⟨H.restrict i, ?_, menu64 hr, logarithmic hr, menu hr, pf_restrict i hp⟩
  intro X _ s L T b p θ a hs hL hA ht hy hθ hu hμ
  exact entropy_bound hr hs hL hA ht hy hθ hu hμ

#print axioms collected_price

end ABCHeight.Tilt.Collect
