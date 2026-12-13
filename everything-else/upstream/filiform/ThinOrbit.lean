module

/- Adapted from OpenAI, openai/math 0a7d702, Decoder/Orbit.lean (Apache-2.0). -/

public import ThinSlot
public import ThinRecover
public import OAI.NumberTheory.ABC.Witt.Defs
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient
public import Mathlib.Algebra.Field.ZMod

/-!
# Normal-form space interface for packets

The coordinates before translation are the variables indexed by `Slot`,
including `centerVar`. For each unitriangular group element require a
translated generic point, subject to triangularity and degree bounds.
Additionally require

* access to the central coordinates after undoing a mask;
* paths for elementary moves, with change of increment preserving
  through-weight jet equalities.

See “Central translations and elementary moves”, the degree calculation in
“Decoding with unrestricted factors”, and “Lowering the degree on an
elementary line”. We anchor each path at a prescribed integer rather than
appealing separately to independence from a choice of lift.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder.Fil

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-- Central vector of the generic point. -/
def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)

/-- Family of polynomial shifts to be realized by unitriangular action. -/
structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  /-- Point obtained by translating generic normal coordinates. -/
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  /-- Translation unitriangular wrt Carnot weight. -/
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  /-- Reading the center after undoing a mask. -/
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  /-- Path anchored at parameter `t`, controlled locally about each parameter `x`. -/
  line (g : G s ℤ) (r : G s ℤ) (hr : Allowed r) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * axis r t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * axis r x) v)

end OAI.NumberTheory.ABC.Decoder.Fil
