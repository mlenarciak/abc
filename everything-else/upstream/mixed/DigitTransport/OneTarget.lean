module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import SharedPolar
public import DigitTransport.Criterion
import DigitTransport.Assembly
import DigitTransport.Fold.SimultaneousTransport
import DigitTransport.Price.RepeatedTarget

namespace OAI.NumberTheory.ABC.DigitTransport

/-- Simultaneous transport and the price obstruction rule out a single saving target. -/
public theorem one_target (shared : Polar.Shared.SharedInput) : Criterion :=
  Assembly.criterion_of_transport (Polar.Shared.polar_of_shared shared) Fold.simultaneous_transport Price.obstruction

end OAI.NumberTheory.ABC.DigitTransport
