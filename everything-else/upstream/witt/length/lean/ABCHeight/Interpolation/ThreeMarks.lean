import ABCHeight.Interpolation.Simultaneous

/-! # The three-mark form, with an explicit finite sum of floors -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- In characteristic p the first missing slot occurs at r = p^3.
The sum over b < r includes every nonzero floor. -/
theorem three_marks_degree (v : Fin 3 → K) (hv : IndependentMarks p v)
    (P : BPoly K) {r L D₀ D₁ m w : ℕ}
    (hr : 1 ≤ r) (hn : P ≠ 0) (hs : bUses r P)
    (hh : IsWeightedHomogeneous bWeight P L) (hb : degreeOf none P ≤ D₀)
    (h₁ : ∀ i, degreeOf none (aeval (bMark (v i)) P) ≤ D₁)
    (hw : ∀ e ∈ P.support, m ≤ ordinary e.some ∧ ordinary e.some ≤ m+w) :
    (p-1)*L ≤ (p-1)*(r*D₁ + D₀*(∑ b ∈ range r, r / p^(3*b))) + (r/p^3)*p*w := by
  have hp := (Fact.out : p.Prime).one_lt
  have ht : r < (p^3)^r := Nat.lt_pow_self (one_lt_pow₀ hp (by decide : (3:ℕ) ≠ 0))
  have h := simultaneous_degree v hv (by decide) P hr ht hn hs hh hb h₁ hw
  rw [mul_comm D₀]
  simpa only [floors, pow_mul] using h

/-- Below p^3 the width term vanishes. -/
theorem three_marks_full_rank (v : Fin 3 → K) (hv : IndependentMarks p v)
    (P : BPoly K) {r L D₀ D₁ : ℕ}
    (hr : 1 ≤ r) (ht : r < p^3) (hn : P ≠ 0) (hs : bUses r P)
    (hh : IsWeightedHomogeneous bWeight P L) (hb : degreeOf none P ≤ D₀)
    (h₁ : ∀ i, degreeOf none (aeval (bMark (v i)) P) ≤ D₁) :
    L ≤ r*(D₀ + D₁) :=
  simultaneous_full_rank v hv (by decide) P hr ht hn hs hh hb h₁

end ABCHeight.Interpolation
