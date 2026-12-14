import ABCHeight.Interpolation.MarkedPowers

/-!
# Several additive shifts

This is the dehomogenized estimate with an explicit nonvanishing
hypothesis on the marked sums of powers. The degree costs on the
individual marks are allowed to be different.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

/-- Every nonzero polynomial in slots 0,…,r-1 is nonzero on the
power sums with the given marks. This is precisely the algebraic
independence condition needed in the full-rank case. -/
def Separates (r q : ℕ) (c : ℕ → K) : Prop :=
  ∀ P : MP K, P ≠ 0 → Uses r P → aeval (powSums q c) P ≠ 0

/-- Nonuniform marked sums bound. -/
theorem several_shifts (P : MP K) {r L D₀ q : ℕ} (D : ℕ → ℕ) (c : ℕ → K)
    (hr : 1 ≤ r) (hs : Uses r P)
    (hu : ∀ d ∈ P.support, weight d ≤ L)
    (h₀ : ∀ d ∈ P.support, L ≤ weight d + D₀)
    (h₁ : ∀ j < q, ∀ d ∈ (aeval (markShift (c j)) P).support, L ≤ weight d + D j)
    (hw : aeval (powSums q c) P ≠ 0) :
    L ≤ r*D₀ + ∑ j ∈ range q, D j := by
  let S := aeval (powSums q c) P
  have he : Envelope q (fun _ => 1) (L-D₀) L S :=
    Envelope.eval P hs (powSums q c) (fun i => i+1) (fun i => i+1)
      (fun i _ => powers_envelope q c i)
      (fun i hi => Nat.sub_le_iff_le_add.mpr (h₀ i hi)) hu
  refine diagonal_polynomial S D hr hw he.uses he.upper
    (fun d hd => Nat.sub_le_iff_le_add.mp (he.lower d hd)) ?_
  intro j hj d hd
  unfold S at hd
  rw [powers_composition hj] at hd
  obtain ⟨_, e, he', hle, _⟩ :=
    Envelope.eval_witness _ (mark_uses P hs (c j)) _ (fun i => i+1)
      (fun i => (i+1)*r) (remainder_bounds hj c) hd
  exact (h₁ j hj e he').trans (Nat.add_le_add_right hle _)

/-- Uniform full-rank additive interpolation. -/
theorem additive_interpolation (P : MP K) {r L D₀ D₁ : ℕ} (c : ℕ → K)
    (hr : 1 ≤ r) (hn : P ≠ 0) (hs : Uses r P)
    (hu : ∀ d ∈ P.support, weight d ≤ L)
    (h₀ : ∀ d ∈ P.support, L ≤ weight d + D₀)
    (h₁ : ∀ j < r, ∀ d ∈ (aeval (markShift (c j)) P).support, L ≤ weight d + D₁)
    (hind : Separates r r c) :
    L ≤ r * (D₀ + D₁) := by
  have h := several_shifts P (fun _ => D₁) c hr hs hu h₀ h₁ (hind P hn hs)
  simpa only [sum_const, card_range, smul_eq_mul, mul_add] using h

end ABCHeight.Interpolation
