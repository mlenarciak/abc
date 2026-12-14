import RankGrids
import Orders
import ABCHeight.Descent.Iterated

/-!
# Attainable weights of actual multivariate polynomials

The field, scale and translate labels may all vary between ranks.
No existence assumption is used inside the degree bound.
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

/-- Attainability in an arbitrary field in the indicated universe. The
normalization is by an arbitrary positive real scale. Rank zero is omitted. -/
def Attains (v : Profile) (k N r : ℕ) (X : ℝ) : Prop :=
  0 < r ∧ ∃ (F : Type) (_ : Field F) (s : Finset F) (D : F → ℝ)
    (ℓ : ℕ → F) (τ : ℝ) (P : ZP ℕ F), Labels v k N τ s D ℓ ∧ Admissible s D r (τ*X) P

variable {F : Type} [Field F] {v : Profile} {k N base r : ℕ}
    {s : Finset F} {D : F → ℝ} {ℓ : ℕ → F} {τ X h : ℝ} {P : ZP ℕ F}

theorem aggregate_of_polynomial (hl : Labels v k N τ s D ℓ)
    (q : Admissible s D r X P) (hh : 0 ≤ h) (hr : (r:ℝ)+2 ≤ N*(2+h)) :
    Aggregate r h (v.twiceOrigin/2) (r/2) (bills v k r h) (shares r h) (X/τ) (Tangent.mass P/τ) := by
  apply hl.normalize hh hr
  exact q.iterate hl.origin.1 hh (fun i _ => hl.list hh hr i)

theorem one_rank (q : Attains v k N 1 X) : X ≤ (v.twiceOrigin:ℝ)/2 := by
  obtain ⟨_, K, inst, s, D, ℓ, τ, P, hl, hP⟩ := q
  apply le_of_mul_le_mul_left _ hl.scale
  exact (hP.small hl.origin.1 le_rfl).trans hl.origin.2.le

theorem finite_ranks (hn : r+2 ≤ N*2) (hr : 2 ≤ r) (q : Attains v k N r X) :
    X ≤ (numerator v r:ℝ)/(6*((r:ℝ)+2)) := by
  obtain ⟨_, K, inst, s, D, ℓ, τ, P, hl, hP⟩ := q
  have hh : (r:ℝ)+2 ≤ (N:ℝ)*(2+0) := by
    rw [add_zero]
    exact_mod_cast hn
  have hx := aggregate_of_polynomial hl hP le_rfl hh
  have hp := short_ranks hr hx
  rwa [mul_div_cancel_left₀ _ hl.scale.ne'] at hp

end ABCHeight.Descent.Check
