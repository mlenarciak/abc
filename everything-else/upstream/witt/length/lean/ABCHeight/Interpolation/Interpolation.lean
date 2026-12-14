import ABCHeight.Interpolation.Triangular
import ABCHeight.Interpolation.Diagonal

/-! # The dehomogenized sharp two-degree theorem

For a polynomial homogeneous of weight L in B,H₁,…,Hᵣ,
setting B=1 identifies its monomials with the terms of a polynomial P
in the H variables alone. A B-degree bound D is precisely the lower
weight condition L ≤ weight d + D on those monomials.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

/-- Sharp interpolation inequality with dehomogenized hypotheses. The bounded
translated degree uses the coefficients of H(t)/(1-Bt), specialized at B=1. -/
theorem sharp_interpolation (P : MP K) {r L D₀ D₁ : ℕ}
    (hr : 0 < r) (hP : P ≠ 0)
    (hs : ∀ d ∈ P.support, d.support ⊆ range r)
    (hu : ∀ d ∈ P.support, weight d ≤ L)
    (h₀ : ∀ d ∈ P.support, L ≤ weight d + D₀)
    (h₁ : ∀ d ∈ (aeval (partialSums (K:=K)) P).support, L ≤ weight d + D₁) :
    L ≤ r * (D₀ + D₁) := by
  have hc : ∀ x ∈ P.support.image staircase, staircaseCoeff P x ≠ 0 := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [staircaseCoeff_apply]
    exact mem_support_iff.mp hd
  have hshape : ∀ x ∈ P.support.image staircase, Shape r r L (L-D₀) 0 x := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact staircase_shape (hs d hd) (hu d hd) (h₀ d hd)
  obtain ⟨d, _, hj, hb⟩ := partition_interpolation _ _ le_rfl
    (image_nonempty.mpr (support_nonempty.mpr hP)) hc hshape
  rw [← jet_coeff, ← composed_eq P hs] at hj
  obtain ⟨e, he, hle⟩ := triangular_preserves (mem_support_iff.mpr hj)
  rw [encode_weight] at hle
  have h₁' : L ≤ wt r d + D₁ := (h₁ e he).trans (Nat.add_le_add_right hle _)
  have h₀' : L ≤ L - D₀ + D₀ := by omega
  have hrr : (r+r-1)*L + L = (r+r)*L := by
    rw [← Nat.succ_mul, show (r+r-1).succ = r+r by omega]
  rw [mul_zero, add_zero] at hb
  linarith only [hb, Nat.mul_le_mul_left r h₀', Nat.mul_le_mul_left r h₁', hrr]

end ABCHeight.Interpolation
