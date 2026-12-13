module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Params
public import OAI.NumberTheory.ABC.Transport.Shuttle
public import OAI.NumberTheory.ABC.Transport.BoxSpec
public import FilTiny
public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule

/-!
# Conditions for expanding and folding paths

Sections 8–9 of OpenAI's *Effective abc and exceptional hypersurfaces for
higher sums* adapt box expansion from *Witt jets, the abc conjecture,
and uniform heights on marked curves*. Here the expansion must respect
explicit dimension and height bounds and allow folding modulo any
auxiliary prime.

The relation `Routing.ride` allows reversal, composition and batching
of steps. A `Routing.Shuttle` between boxes gives transport between
uniform lists of any common length divisible by a prescribed integer.
In the application the relation tracks ordinary transport and padded
transports with congruent matrices for the target and each replacement.
The expansion proof needs only the routing laws and `CanMove`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.DigitTransport.Fold

open ABC Decoder Transport Real

variable (p : Params) {I : Type}

/-- Height bounds for the target and the replacement labels, respectively. -/
def labelCost (a b : ℝ) : Option I → ℝ
  | none => a
  | some _ => b

@[simp] theorem labelCost_none (a b : ℝ) : labelCost (I := I) a b none = a := rfl
@[simp] theorem labelCost_some (a b : ℝ) (i : I) : labelCost a b (some i) = b := rfl

/-- Availability of elementary moves on a list of nodes. In ordinary transport
the analogous `Transport.Hermite.Spec` uses integral Hermite matrices.
Connecting the folded moves costs at most `1 / p.X ^ 40` in additional
leakage and allows a smaller height bound. -/
def CanMove (R : Routing (ABCHeight.Filiform.Mask p.s) (Option I → ℝ)) : Prop :=
  ∀ σ : ℝ, 1 / p.X ^ 510 ≤ σ → σ ≤ p.σ.a / (2 * (p.s : ℝ)^3) →
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * p.q ∧
      ∀ (i : Fin p.s) (g : ABCHeight.Filiform.Mask p.s) (t : ℤ),
        R.ride (fun j : Fin m × Fin ν => g * ABCHeight.Filiform.simple i (j.1.val : ℤ))
          (fun j => g * ABCHeight.Filiform.simple i (t + j.1.val))
          (labelCost (10 * m * ν * log (2 + m + |(t : ℝ)|)) (p.q * p.X^600))
          (10 * (p.s : ℝ)^3 * σ / p.σ.a + 1 / p.X^40)

/-- Expansion between boxes, with explicit size/leakage bounds and controlled
height costs on both the original path and its folds. The ending log-scale
`B` is on the geometric grid beginning at `A`.

The cost is linear in `B` on the original path and uniformly bounded by
`p.q * p.X ^ 610` on the folds. -/
def CanExpand (R : Routing (ABCHeight.Filiform.Mask p.s) (Option I → ℝ)) : Prop :=
  ∀ (A : ℝ) (j : ℕ) (B : ℝ), (10000000000000 * (p.s : ℝ)^10) ≤ A → A ≤ (p.s : ℝ)^220 →
    B = Expansion.level p.s A j → B ≤ p.X^1000 → 4 * (p.s:ℝ) * A ≤ B →
      ∃ D : ℕ, log D ≤ p.X^1100 ∧
        Routing.Shuttle R (fun g : ABCHeight.Filiform.Box p.s A => g.val) (fun g : ABCHeight.Filiform.Box p.s B => g.val)
          (labelCost (p.q * B * exp (A / 16 + (10000000000000 * (p.s : ℝ)^10))) (p.q * p.X^610))
          (2 * exp (-A / 16 + (10000000000000 * (p.s : ℝ)^10))) D

end OAI.NumberTheory.ABC.DigitTransport.Fold
