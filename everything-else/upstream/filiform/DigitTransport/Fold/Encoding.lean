module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Fold.Padding
public import OAI.NumberTheory.ABC.Effective.Fold.FoldableTransport
public import DigitTransport.Fold.ExpansionBounds
import DigitTransport.Fold.SmallMasks
import DigitTransport.Bounds

/-!
# Encoding masks along a folded path

At the target we multiply each mask on the left by a buffer mask.
At a replacement prime `ℓ` we first reduce the entries modulo `ℓ^s`.
Matches between lists survive this encoding.

Reduction to chosen representatives need not preserve multiplication.
The additional buffer index lets us pass between small representatives
of a single residue class using `Pad.to_enc` and `Pad.of_enc`.
-/

@[expose] public section

noncomputable section
open ABCHeight.Filiform (Tiny reduce red_reduce red_mul red_simple red_center)

namespace OAI.NumberTheory.ABC.DigitTransport.Fold
open OAI.NumberTheory.ABC.Effective.Fold
open ABC.Transport ABC.Decoder

variable {p : Params} {P : PacketSys (ABCHeight.Filiform.Mask p.s)} {L : ℝ}

/-- A tiny representative at each replacement scenario. -/
def FitsLabel (x : p.Label → ABCHeight.Filiform.Mask p.s) : Prop :=
  ∀ ℓ : p.primes, Tiny (p.X ^ 10) (x (some ℓ)) ∧
    ABCHeight.Filiform.red p.s ℓ (x (some ℓ)) = ABCHeight.Filiform.red p.s ℓ (x none)

/-- Use canonical representatives in the replacements. -/
def rep (x : ABCHeight.Filiform.Mask p.s) : p.Label → ABCHeight.Filiform.Mask p.s
  | none => x
  | some ℓ => reduce ℓ x

lemma fits_rep (x : ABCHeight.Filiform.Mask p.s) : FitsLabel (rep x) :=
  fun ℓ => ⟨(p.tiny_reduce ℓ x).mono (pow_le_pow_right₀ p.one_le_X (by decide)),
    red_reduce _ x⟩

namespace Pad

variable (b : Pad p P L)

/-- The encoding for folding. -/
def enc (i : p.Label) (x : ABCHeight.Filiform.Mask p.s) (j : b.I) : ABCHeight.Filiform.Mask p.s :=
  b.mask j * rep x i

/-- `FoldRide` with this encoding makes a routing. -/
def routing : Routing (ABCHeight.Filiform.Mask p.s) (p.Label → ℝ) where
  ride := FoldRide P Subtype.val b.enc
  mono := FoldRide.mono
  symm := FoldRide.symm
  trans := FoldRide.trans
  reindex := FoldRide.reindex
  of_match := FoldRide.of_match
  batch := FoldRide.batch
  leftTranslate _ := FoldRide.leftTranslate

variable {x y : p.Label → ABCHeight.Filiform.Mask p.s}

/-- Pay for a repair, except in the original scenario where identity suffices. -/
private lemma amendment (hx : FitsLabel x) (hy : FitsLabel y) (h : x none = y none) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.mask j * y i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) := by
  classical
  choose R good rid using fun ℓ =>
    b.repair ℓ (hx ℓ).1 (hy ℓ).1 (by rw [(hx ℓ).2, (hy ℓ).2, h])
  refine ⟨fun i => i.elim 1 R, ?_, fun ℓ => (rid ℓ).trans (red_one ℓ.val).symm⟩
  rintro (_ | ℓ)
  · apply Good.one
    have := p.X_pos
    simp [h]
    positivity
  · exact good ℓ

/-- Pass to canonical representatives, with padding. -/
theorem to_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.mask j * x i) (fun i j => b.enc i (x none) j)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment hx (fits_rep (x none)) rfl

/-- Pass to any tiny representatives, with padding. -/
theorem of_enc (hx : FitsLabel x) :
    FamilyTrip P Subtype.val (fun i j => b.enc i (x none) j) (fun i j => b.mask j * x i)
      (labelCost 0 (p.q * p.X ^ 200)) (1 / p.X ^ 50) :=
  b.amendment (fits_rep (x none)) hx rfl

end Pad
end OAI.NumberTheory.ABC.DigitTransport.Fold
