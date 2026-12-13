module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Cost.FinalAssembly
import OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ABC.Cost.UpperRecovery
import DigitTransport.Cost.StackBoundApply
import DigitTransport.Cost.MarkedResult
import DigitTransport.Cost.TailResult
import DigitTransport.Cost.RestoreResult
import OAI.NumberTheory.ABC.Cost.FocusResult

/-!
# Price obstruction (ABC §§9–12)

Statement: `ABC.Cost.Data`.
Assembly by component interfaces: `ABC.Cost.FinalAssembly`.
Here we discharge those interfaces.
-/

namespace OAI.NumberTheory.ABC.DigitTransport.Cost
open OAI.NumberTheory.ABC.Cost

/-- Price with menu and recovery. -/
public theorem prices (K : Type) [Field K] [NumberField K] :
    ∃ H : ExtendedRiemannHypothesis.ColdPrice K, HeightPrice.Menu H ∧ Recovery H := by
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  exact ⟨H, menu, recovery_of_productFormulaAt H pf⟩

/-- Price jump at a single winning label
(Lemma `lem:price-jump` for effective abc in stack form). -/
public theorem price_jump : PriceJump :=
  price_jump_of boundSpec markedBound (testSpec tailSpec) activation

/-- Transport and saving are incompatible (`assembly:impossible`). -/
public theorem no_transport : NoTransport :=
  noTransport_of prices boundSpec price_jump

end OAI.NumberTheory.ABC.DigitTransport.Cost
