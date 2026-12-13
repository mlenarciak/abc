module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Fold.Network
import DigitTransport.Fold.NetworkConstruction
import DigitTransport.Fold.CongruenceBridge
import DigitTransport.Fold.ElementaryMove
import DigitTransport.Fold.BoxExpansion
import DigitTransport.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Folding result for the one-target argument

Combine box expansion and repair modulo the auxiliary primes to construct the network.
-/

namespace OAI.NumberTheory.ABC.DigitTransport.Fold

/-- Transport for a target and congruent replacements. -/
public theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    (by scl only [p.bounds, r.bounds]) (by scl only [p.bounds, r.bounds])
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.DigitTransport.Fold
