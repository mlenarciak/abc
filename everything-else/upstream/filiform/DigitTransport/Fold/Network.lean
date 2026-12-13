module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Params
public import OAI.NumberTheory.ABC.Transport.BoxSpec
public import FilTiny
public import OAI.NumberTheory.ABC.Transport.Defs
public import FilSpec

@[expose] public section

namespace OAI.NumberTheory.ABC.DigitTransport.Fold

open ABC Decoder Transport Real

noncomputable section

variable (p : Params)

/-- Two stages of transports compatible modulo auxiliary primes. -/
structure Network (P : PacketSys (ABCHeight.Filiform.Mask p.s)) (y : p.Label → Fin p.σ.n → ℤ) where
  start : ℝ
  hub : ℝ
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size : log (Fintype.card D) ≤ p.H ^ 3
  size_minus : log (Fintype.card (ABCHeight.Filiform.Box p.s start)) ≤ p.σ.B
  size_plus : log (Fintype.card (ABCHeight.Filiform.Box p.s hub)) ≤ p.σ.cmask * p.σ.B
  minus : D → ABCHeight.Filiform.Box p.s start
  plus : D → ABCHeight.Filiform.Box p.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  via : Matrix D D ℤ
  leg : p.Label → Fin p.σ.n → Matrix D D ℤ
  via_good (i : p.Label) :
    Good P (fun x => (minus x).val) (fun x => (plus x).val)
      via (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) :
    Good P (fun x => (plus x).val) (fun x => (plus x).val * ABCHeight.Filiform.center p.s (y i j))
      (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  leg_cong (ℓ : p.primes) (j) : red ℓ (leg (some ℓ) j) = red ℓ (leg none j)

attribute [instance] Network.fin Network.dec Network.nonempty

end

/-- Folding proposition, rational rank-two variant. -/
def SimultaneousTransport : Prop :=
  ∀ (p : Params) (P : PacketSys (ABCHeight.Filiform.Mask p.s)) (y : p.Label → Fin p.σ.n → ℤ),
    P.MaskStrong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    Nonempty (Network p P y)

end OAI.NumberTheory.ABC.DigitTransport.Fold
