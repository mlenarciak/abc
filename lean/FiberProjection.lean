import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic.Ring

/-!
The linear algebra of selecting one primary component over a finite
truncation. Multiplication by a lift of a residue idempotent need not be
idempotent. A high enough power nevertheless has exactly the desired rank.
-/

open Module Polynomial Finset

namespace FiberProjection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem rank_of_lift (u : End K V) (a b t : ℕ)
    (hu : ((u - 1) * u) ^ t = 0)
    (hc : u.charpoly = X ^ a * (X - C 1) ^ b) :
    finrank K (LinearMap.range (u ^ t)) = b := by
  have hnil : (u - 1) ^ t * u ^ t = 0 := by
    have H : Commute (u - 1) u := (Commute.refl u).sub_left (Commute.one_left u)
    rwa [H.mul_pow] at hu
  have hr : LinearMap.range (u ^ t) ≤ u.genEigenspace 1 t := by
    rintro x ⟨y, rfl⟩
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, one_smul,
      ← Module.End.mul_apply, hnil, LinearMap.zero_apply]
  have h1 := (Submodule.finrank_mono hr).trans (LinearMap.finrank_genEigenspace_le u 1 t)
  have h0 := LinearMap.finrank_genEigenspace_le u 0 t
  have hX : (X ^ a : K[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have hX' : ((X - C 1) ^ b : K[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [hc, rootMultiplicity_mul_X_sub_C_pow hX,
    rootMultiplicity_eq_zero (by simp [IsRoot]), zero_add] at h1
  have hzero := rootMultiplicity_mul_X_sub_C_pow (p := (X - C 1) ^ b)
    (a := (0 : K)) (n := a) hX'
  have hh : ¬ IsRoot ((X - C 1) ^ b : K[X]) 0 := by simp [IsRoot]
  rw [rootMultiplicity_eq_zero hh, zero_add, map_zero, sub_zero, mul_comm] at hzero
  rw [Module.End.genEigenspace_zero_nat, hc, hzero] at h0
  have ht := LinearMap.charpoly_natDegree u
  rw [hc, natDegree_mul hX hX', natDegree_pow, natDegree_pow, natDegree_X,
    natDegree_X_sub_C, mul_one, mul_one] at ht
  have he := (u ^ t).finrank_range_add_finrank_ker
  omega

/-- The diagonal blocks on the associated graded are projections. The
off-diagonal blocks of multiplication by the lift can be arbitrary. -/
theorem rank_on_blocks {ι α : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (v : Basis ι K V) (w : ι → α) (u : End K V) (t : ℕ)
    (hu : ((u - 1) * u) ^ t = 0)
    (ht : (LinearMap.toMatrix v v u).BlockTriangular w)
    (a b : α → ℕ)
    (hc : ∀ i ∈ image w univ, ((LinearMap.toMatrix v v u).toSquareBlock w i).charpoly =
        X ^ a i * (X - C 1) ^ b i) :
    finrank K (LinearMap.range (u ^ t)) = ∑ i ∈ image w univ, b i := by
  apply rank_of_lift u (∑ i ∈ image w univ, a i) _ t hu
  rw [← LinearMap.charpoly_toMatrix u v, Matrix.BlockTriangular.charpoly _ ht,
    prod_congr rfl hc, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]

end FiberProjection

#print axioms FiberProjection.rank_of_lift
#print axioms FiberProjection.rank_on_blocks
