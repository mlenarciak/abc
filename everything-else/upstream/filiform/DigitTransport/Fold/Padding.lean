module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
public import DigitTransport.Params
public import OAI.NumberTheory.ABC.Transport.BoxSpec
public import FilTiny

/-!
# Padded transports between congruent masks

The buffer list `Pad` supplies an independent index for reconnecting
consecutive layers of a folded path. For small masks `x` and `y`
congruent modulo `ℓ^s`, `Pad.repair` transports the list of products
`g * x` to the list of products `g * y`. Its matrix reduces to the
identity modulo `ℓ`.
-/

@[expose] public section
noncomputable section
open ABCHeight.Filiform (Tiny reduce red_reduce red_mul red_simple red_center)

namespace OAI.NumberTheory.ABC.DigitTransport.Fold
open OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

/-- A repeated box list at log scale L serving as buffer. -/
structure Pad (p : Params) (P : PacketSys (ABCHeight.Filiform.Mask p.s)) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  box : I → ABCHeight.Filiform.Box p.s L
  even : EvenFibers box
  log_card : log (Fintype.card I) ≤ p.X ^ 200
  match_small {x : ABCHeight.Filiform.Mask p.s} : Tiny (p.X ^ 10) x →
    Match (fun i => (box i).val) (fun i => (box i).val * x) (1 / p.X ^ 50)
  repair (ℓ : p.primes) {x y : ABCHeight.Filiform.Mask p.s} :
    Tiny (p.X ^ 10) x → Tiny (p.X ^ 10) y → ABCHeight.Filiform.red p.s ℓ x = ABCHeight.Filiform.red p.s ℓ y →
    IdTrip P ℓ (fun i => (box i).val * x) (fun i => (box i).val * y)
      (p.q * p.X ^ 200) (1 / p.X ^ 50)

attribute [instance] Pad.finite Pad.nonempty

/-- The repeated mask list. -/
abbrev Pad.mask {p : Params} {P : PacketSys (ABCHeight.Filiform.Mask p.s)} {L : ℝ} (b : Pad p P L)
    (i : b.I) : ABCHeight.Filiform.Mask p.s :=
  (b.box i).val

end OAI.NumberTheory.ABC.DigitTransport.Fold
