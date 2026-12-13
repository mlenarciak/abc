module

public import LogPrice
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
Logarithmic menu with the same product formula over every number field.
The descent is OpenAI's construction at commit 0a7d702, HeightPrice/Close,
Apache-2.0. We add the stronger price inequality for this very functional.
-/

namespace ABCHeight.Tilt

open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

open IntermediateField in
public theorem logarithmic_price :
    ∀ (K : Type) [Field K] [NumberField K],
      ∃ H : ColdPrice K, LogMenu H ∧ Menu H ∧ H.ProductFormulaAt (RingHom.id K) := by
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
  -- Both properties for one price.
  obtain ⟨H, ha, htp⟩ := exists_of_heightObstruction heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height ha) htp
  exact ⟨H.restrict i, logarithmic (arch_restrict i ha), menu (arch_restrict i ha), pf_restrict i hp⟩

#print axioms logarithmic_price

end ABCHeight.Tilt
