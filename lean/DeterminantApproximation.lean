import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Finset.Piecewise

/-!
Determinantal divisibility from an integral approximation of low rank.
The rows of the approximation need only have small rank
after embedding in a field. In particular no integral coordinates for a
basis of that span are needed.
-/

namespace DeterminantApproximation

open Matrix Finset

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Field K]

private theorem det_mem {M : Matrix ι ι R} {I : Ideal R} {e : ι → ℕ}
    (h : ∀ i j, M i j ∈ I ^ e i) :
    M.det ∈ I ^ (∑ i, e i) := by
  rw [← det_transpose, det_apply']
  apply Submodule.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  rw [← prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  exact h i (σ i)

private theorem few_low_rows (f : R →+* K) (hf : Function.Injective f)
    (M L : Matrix ι ι R) (S : Finset ι) (h : ∀ i ∈ S, M i = L i)
    (hdet : M.det ≠ 0) : S.card ≤ (f.mapMatrix L).rank := by
  have hdet' : (f.mapMatrix M).det ≠ 0 := by
    rw [← f.map_det]
    exact fun h0 => hdet (hf (by rw [h0, map_zero]))
  have hrow : LinearIndependent K (fun i => (f.mapMatrix M) i) := by
    by_contra hn
    exact hdet' (Matrix.det_eq_zero_of_not_linearIndependent_rows hn)
  have hc := hrow.comp (Subtype.val : ↥S → ι) Subtype.val_injective
  have he : ((fun i => (f.mapMatrix M) i) ∘ (Subtype.val : ↥S → ι)) =
      ((f.mapMatrix L).submatrix (Subtype.val : ↥S → ι) id).row := by
    funext i j
    change f (M i.val j) = f (L i.val j)
    rw [h i.val i.property]
  rw [he] at hc
  have hr := (f.mapMatrix L).rank_submatrix_le (Subtype.val : ↥S → ι) id
  rwa [hc.rank_matrix, Fintype.card_coe] at hr

/-- If M agrees modulo I^s with a matrix of rank at most r over K, then
the full determinant belongs to I^(s * (number of rows - r)). -/
theorem rank_saving (f : R →+* K) (hf : Function.Injective f)
    (M L : Matrix ι ι R) (I : Ideal R) (s r : ℕ)
    (hr : (f.mapMatrix L).rank ≤ r)
    (h : ∀ i j, M i j - L i j ∈ I ^ s) :
    M.det ∈ I ^ ((Fintype.card ι - r) * s) := by
  let D := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
  have hex : M.det = ∑ S : Finset ι, D (S.piecewise L (M - L)) := by
    rw [← D.map_add_univ]
    change M.det = (L + (M - L) : Matrix ι ι R).det
    rw [add_sub_cancel]
  rw [hex]
  apply Submodule.sum_mem
  intro S _
  let A : Matrix ι ι R := S.piecewise L (M - L)
  change A.det ∈ _
  by_cases hn : A.det = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have hS : S.card ≤ r :=
    le_trans (few_low_rows f hf A L S (by intro i hi; simp [A, hi]) hn) hr
  let e (i : ι) := if i ∈ Sᶜ then s else 0
  have he : ∑ i, e i = Sᶜ.card * s := by
    dsimp [e]
    rw [Finset.sum_ite_mem]
    simp
  have hle : (Fintype.card ι - r) * s ≤ ∑ i, e i := by
    rw [he, Finset.card_compl]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hS _)
  apply Ideal.pow_le_pow_right hle
  apply det_mem
  intro i j
  by_cases hi : i ∈ S
  · simp [e, hi]
  · simpa [e, A, hi] using (h i j)

end DeterminantApproximation

#print axioms DeterminantApproximation.rank_saving
