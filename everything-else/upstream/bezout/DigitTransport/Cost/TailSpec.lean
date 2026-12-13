module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import OAI.NumberTheory.ABC.Cost.Tail
public import DigitTransport.Cost.Stack
public import DigitTransport.Cost.SlantedMask
public import OAI.NumberTheory.ABC.Cost.UpperDefs

/-!
# Price of the stacked tail

Interface for the key saving in Section 11.1, after moving packet legs but
before restoring the other indices (copying the input mask, sending probe rows and
decoding at T). See also `ABC.Cost.Tail` defining the array.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.DigitTransport.Cost
open OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor NumberField
open Fintype (card)
open Real (log)

/-- For the plan-view sites A,L,M,T, price of the stack of high-discrepancy
terms before restoring the other indices. `HasMid` is needed for the analysis
with two cuts and thus only the size here appears in the budget hypothesis. -/
def TailSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ},
    R.HasMid w n → 2 ≤ w →
    Nat.card ((Fin σ.n → r.B) × d.DN × (Fin σ.N × d.DN) × (Fin σ.n → r.V) × d.PlusN) ≤ n →
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tagged (fun y => d.plus ∘ y) (tailTensor σ.beta d.minus d.plus (fun i j => Transport.red p (d.R i j))
        r.Fminus r.Fplus))
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 14 +
        dist σ.scene.M σ.scene.T * log (card d.PlusN))

end OAI.NumberTheory.ABC.DigitTransport.Cost
