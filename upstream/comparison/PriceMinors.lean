module

public import OAI.NumberTheory.Transcendence.Shared.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
For a matrix congruence A ≡ B mod z, a full minor of A is divisible
by the power of z given by its rank loss. The rank of B is computed
over any field containing the coefficient ring. No Smith normal form,
unramifiedness or reduction-field choice is required.
-/

noncomputable section
namespace ABCHeight.Minors

open Matrix Finset

variable {R K m n : Type*} [CommRing R] [Field K]
  [Fintype m] [Fintype n] [DecidableEq n]

private def blend (s : Finset n) (B E : Matrix n n R) : Matrix n n R :=
  Matrix.of (s.piecewise B E)

private lemma det_expand (B E : Matrix n n R) :
    (B + E).det = ∑ s : Finset n, (blend s B E).det := by
  exact (detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).map_add_univ B E

private lemma pivots (φ : R →+* K) (hφ : Function.Injective φ)
    (s : Finset n) (B E : Matrix n n R) (h : (blend s B E).det ≠ 0) :
    s.card ≤ (B.map φ).rank := by
  have hd : ((blend s B E).map φ).det ≠ 0 := by
    erw [← φ.map_det,← map_zero φ]
    exact hφ.ne h
  have hr : LinearIndependent K (((B.map φ).submatrix (Subtype.val : s → n) id).row) := by
    have hh := (linearIndependent_rows_of_det_ne_zero hd).comp
      (Subtype.val : s → n) Subtype.val_injective
    have he : (((B.map φ).submatrix (Subtype.val : s → n) id).row) =
        ((blend s B E).map φ).row ∘ (Subtype.val : s → n) := by
      ext i j
      change φ (B i j) = φ (blend s B E i j)
      simp [blend,Finset.piecewise]
    rwa [he]
  simpa only [hr.rank_matrix,Fintype.card_coe] using
    (B.map φ).rank_submatrix_le (Subtype.val : s → n) id

private lemma row_dvd (C : Matrix n n R) (S : Finset n) (z : R)
    (hc : ∀ i ∈ S, ∀ j, z ∣ C i j) : z^S.card ∣ C.det := by
  let d (i : n) := if i ∈ S then z else 1
  have hh (i j) : d i ∣ C i j := by
    unfold d
    split
    · exact hc _ ‹_› _
    · exact one_dvd _
  choose N hN using hh
  have he : C = Matrix.of (fun i j => d i*N i j) := Matrix.ext hN
  have ht : (∏ i, d i) ∣ C.det := by
    erw [he,det_mul_column d (Matrix.of N)]
    exact dvd_mul_right _ _
  simpa [d] using ht

public theorem det_dvd (φ : R →+* K) (hφ : Function.Injective φ)
    (A B : Matrix n n R) (z : R) (hc : ∀ i j, z ∣ A i j - B i j) :
    z^(Fintype.card n - (B.map φ).rank) ∣ A.det := by
  have hx : A.det = ∑ s : Finset n, (blend s B (A-B)).det := by
    rw [← det_expand,add_sub_cancel]
  rw [hx]
  refine Finset.dvd_sum fun s _ => ?_
  by_cases hh : (blend s B (A-B)).det = 0
  · rw [hh]
    exact dvd_zero _
  have hs : Fintype.card n - (B.map φ).rank ≤ sᶜ.card := by
    rw [Finset.card_compl]
    exact Nat.sub_le_sub_left (pivots φ hφ s B (A-B) hh) _
  refine (pow_dvd_pow z hs).trans (row_dvd _ _ _ ?_)
  intro i hi j
  simpa [blend,Finset.piecewise,mem_compl.mp hi] using hc i j

omit [DecidableEq n] [Fintype m] in
public theorem minor_dvd (φ : R →+* K) (hφ : Function.Injective φ)
    (A B : Matrix m n R) (z : R) (hc : ∀ i j, z ∣ A i j - B i j)
    {r : ℕ} (f : Fin r → m) (g : Fin r → n) :
    z^(r - (B.map φ).rank) ∣ (A.submatrix f g).det := by
  have hh := det_dvd φ hφ (A.submatrix f g) (B.submatrix f g) z
    (fun i j => hc (f i) (g j))
  rw [Fintype.card_fin] at hh
  exact (pow_dvd_pow z (Nat.sub_le_sub_left ((B.map φ).rank_submatrix_le f g) r)).trans hh

#print axioms minor_dvd
end ABCHeight.Minors
