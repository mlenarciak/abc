module

/- Adapted for the filiform mask from OpenAI's Transport/HermiteSpec.lean,
   openai/math 0a7d702 (Apache-2.0). -/

public import OAI.NumberTheory.ABC.Transport.Defs
public import FilSpec
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hermite transport along a line of the filiform mask group

The slots consist of consecutive integer nodes with uniform multiplicity.
The operator is the same integral matrix as in OpenAI's construction.
-/

@[expose] public section

namespace ABCHeight.Filiform.Hermite
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport

/-- At a fixed aperture budget `σ`, for large enough `q` and any strong packet system,
we can transport between the indicated lists in both directions.
Here `m` is node count and `ν` is repetition count. -/
def Spec : Prop :=
  ∀ {s : ℕ} [NeZero s] {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (Mask s), P.MaskStrong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : Mask s) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * ABCHeight.Filiform.simple i (j.1.val : ℤ))
            (fun j => g * ABCHeight.Filiform.simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ)^3 * σ / a)

end ABCHeight.Filiform.Hermite
