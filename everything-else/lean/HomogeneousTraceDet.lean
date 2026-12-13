import HomogeneousTraceRows
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The finite determinant bound for homogeneous rows

In a square minor put the binomial rows first and the homogeneous rows last.
If all the required binomial rows are present, the minor lies in the product
of the predicted powers of the ideal, including at a nonunit common residue.
-/

namespace HomogeneousTraceRows

open Finset Matrix

variable {R : Type*} [CommRing R]

private theorem det_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (I : Ideal R) (e : ι → ℕ)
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

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem shear (M : Matrix (α ⊕ β) (α ⊕ β) R) (I : Ideal R) (e : β → ℕ)
    (U : Matrix β α R)
    (h : ∀ b j, M (.inr b) j - ∑ a, U b a * M (.inl a) j ∈ I ^ e b) :
    M.det ∈ I ^ (∑ b, e b) := by
  let S : Matrix (α ⊕ β) (α ⊕ β) R := fromBlocks 1 0 (-U) 1
  have hs : S.det = 1 := by
    simp [S, det_fromBlocks_zero₁₂]
  have hr : ∀ i j, (S * M) i j ∈ I ^ Sum.elim (fun _ => 0) e i := by
    intro i j
    cases i with
    | inl a => simp
    | inr b =>
      rw [mul_apply, Fintype.sum_sum_type]
      simpa [S, fromBlocks, Matrix.one_apply, neg_mul, Finset.sum_neg_distrib,
        sub_eq_neg_add] using h b j
  have hm := det_mem (S * M) I (Sum.elim (fun _ => 0) e) hr
  simpa [Matrix.det_mul, hs, Fintype.sum_sum_type] using hm

/-- The lower block rows are C-indexed. The row selector hypothesis requires
    every low binomial row which occurs in the expansion, uniformly over columns.
    A single low row may be used for any number of lower block rows. -/
theorem minor_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix (α ⊕ β) (α ⊕ β) R) (I : Ideal R)
    {z t : R} {u : ι → R} {q K N : ℕ} (D : ℕ)
    (n : α ⊕ β → ℕ) (y : α ⊕ β → ι → ℕ) (b : β → ι → ℕ)
    (hn : ∀ s, n s ≤ N) (hy : ∀ s, (∑ i, y s i) ≤ K)
    (hz : z - 1 ∈ I ^ q) (hu : ∀ i, u i - t ∈ I)
    (hC : ∀ c s, M (.inr c) s = entry z t u (n s) K (y s) (b c))
    (hA : ∀ c (j : Index ι N K), weight q (b c) j < D →
      ∃ a : α, ∀ s, M (.inl a) s = basis (n s) (y s) (b c) j) :
    M.det ∈ I ^ (∑ c, (D - ∑ i, b c i)) := by
  let S (c : β) := (univ : Finset (Index ι N K)).filter (fun j => weight q (b c) j < D)
  have hex (c : β) (j : ↥(S c)) : ∃ a : α, ∀ s,
      M (.inl a) s = basis (n s) (y s) (b c) j.val :=
    hA c j.val (mem_filter.mp j.property).2
  let k (c : β) (j : ↥(S c)) := Classical.choose (hex c j)
  let U : Matrix β α R := Matrix.of fun c a =>
    ∑ j ∈ (S c).attach, if k c j = a then coeff z t u (b c) j.val else 0
  apply shear M I (fun c => D - ∑ i, b c i) U
  intro c s
  rw [hC]
  have h := subtract_low_mem I D (y s) (b c) (hn s) (hy s) hz hu
  change entry z t u (n s) K (y s) (b c) - (∑ j ∈ S c,
    basis (n s) (y s) (b c) j * coeff z t u (b c) j) ∈ _ at h
  rw [← sum_attach (S c)] at h
  suffices hh : (∑ a, U c a * M (.inl a) s) =
      ∑ j ∈ (S c).attach, basis (n s) (y s) (b c) j.val * coeff z t u (b c) j.val by
    rw [hh]
    exact h
  simp only [U, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have hj : M (.inl (k c j)) s = basis (n s) (y s) (b c) j.val :=
    Classical.choose_spec (hex c j) s
  simp [hj, mul_comm]

end HomogeneousTraceRows
