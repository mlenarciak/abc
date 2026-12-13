import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
A rank comparison for interpolation determinants using a denominator prime.
After normalization in the local ring the lower-left block is divisible
by a large scalar. Every lost dimension consumes one copy of that scalar
in the determinant of the block-triangular part.
-/

namespace ShellRank

open Matrix

variable {R K m n : Type*} [CommRing R] [Field K]
variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Every mixed determinant with more than rank(A) unchanged rows vanishes. -/
lemma mixed_eq_zero (f : R →+* K) (hf : Function.Injective f)
    (A E : Matrix n n R) (S : Finset n)
    (h : (A.map f).rank + S.card < Fintype.card n) :
    (Matrix.of (S.piecewise E.row A.row)).det = 0 := by
  let B := Matrix.of (S.piecewise E.row A.row)
  by_contra hn
  have hn' : (B.map f).det ≠ 0 := by
    change (f.mapMatrix B).det ≠ 0
    rw [← f.map_det]
    simpa using hf.ne hn
  have hi := (Matrix.linearIndependent_rows_of_det_ne_zero hn').comp
    (fun i : ↥(Sᶜ : Finset n) => i.val) Subtype.val_injective
  let P := (A.map f).submatrix (fun i : ↥(Sᶜ : Finset n) => i.val) id
  have hp : LinearIndependent K P.row := by
    have eq : P.row =
        (fun i => (B.map f) i) ∘ (fun i : ↥(Sᶜ : Finset n) => i.val) := by
      funext i j
      have hi' : i.val ∉ S := Finset.mem_compl.mp i.property
      simp [P, B, Finset.piecewise, hi']
    rw [eq]
    exact hi
  have hr : P.rank ≤ (A.map f).rank := Matrix.rank_submatrix_le _ _ _
  rw [hp.rank_matrix, Fintype.card_coe, Finset.card_compl] at hr
  omega

/-- A deficiency of k dimensions forces k copies of t in the determinant. -/
theorem rank_defect_dvd (f : R →+* K) (hf : Function.Injective f)
    (A E : Matrix n n R) (t : R) (k : ℕ)
    (h : (A.map f).rank + k ≤ Fintype.card n) :
    t^k ∣ (A + t • E).det := by
  let F : MultilinearMap R (fun _ : n => n → R) R :=
    Matrix.detRowAlternating.toMultilinearMap
  change t^k ∣ F (A.row + t • E.row)
  rw [add_comm, F.map_add_univ]
  apply Finset.dvd_sum
  intro S _
  let Y := S.piecewise E.row A.row
  have he : S.piecewise (t • E.row) A.row =
      S.piecewise (fun i => t • Y i) Y := by
    funext i
    by_cases hi : i ∈ S <;> simp [Finset.piecewise,Y,hi]
  rw [he,F.map_piecewise_smul (fun _ => t) Y S, Finset.prod_const, smul_eq_mul]
  by_cases hk : k ≤ S.card
  · exact dvd_mul_of_dvd_left (pow_dvd_pow t hk) _
  · have hm : F Y = 0 := mixed_eq_zero f hf A E S (by omega)
    rw [hm, mul_zero]
    exact dvd_zero _

/-- The gap form for two sets of interpolation columns. -/
theorem block_rank_defect (f : R →+* K) (hf : Function.Injective f)
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (p : R) (w k : ℕ)
    (h : ((fromBlocks A B (p^w • C) D).map f).rank + k ≤
        Fintype.card (m ⊕ n)) :
    p^(w*k) ∣ A.det * D.det := by
  have h0 := rank_defect_dvd f hf (fromBlocks A B (p^w • C) D)
    (fromBlocks 0 0 (-C) 0) (p^w) k h
  rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_add] at h0
  simpa [pow_mul,Matrix.det_fromBlocks_zero₂₁] using h0

end ShellRank
