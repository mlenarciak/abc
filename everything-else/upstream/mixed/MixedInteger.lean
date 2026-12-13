module
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Basic.Real.Basic

/-! A finite square test with integer coefficients may be checked over the reals. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed

open Filter
variable {J : Type} [Fintype J] [DecidableEq J]

private theorem matrix_test {K : Type} [Field K] (T : (J → K) →ₗ[K] (J → K)) :
    Function.Injective T ↔ (LinearMap.toMatrix' T).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have hh : (LinearMap.toMatrix' T).mulVec = ⇑T := by
    funext x
    exact DFunLike.congr_fun (Matrix.toLin'_toMatrix' T) x
  rw [hh]

theorem finite_test
    (T : ∀ (R : Type) [CommRing R], (J → R) →ₗ[R] (J → R))
    (nat : ∀ (R : Type) [CommRing R] (x : J → ℤ) (i : J),
      T R (fun j => (x j : R)) i = (T ℤ x i : R))
    (hinj : Function.Injective (T ℝ)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Function.Injective (T (ZMod p)) := by
  let d := (LinearMap.toMatrix' (T ℤ)).det
  have hd (R : Type) [CommRing R] : (LinearMap.toMatrix' (T R)).det = (d : R) := by
    have hh : LinearMap.toMatrix' (T R) =
        (LinearMap.toMatrix' (T ℤ)).map (Int.castRingHom R) := by
      ext i j
      simp only [LinearMap.toMatrix'_apply, Matrix.map_apply, Int.coe_castRingHom]
      have h := nat R (Pi.single j 1) i
      have hh : (fun k => (((Pi.single j 1 : J → ℤ) k : ℤ) : R)) = Pi.single j (1 : R) := by
        funext k
        by_cases hj : k = j <;> simp [hj]
      rw [hh] at h
      exact h
    rw [hh]
    exact ((Int.castRingHom R).map_det (LinearMap.toMatrix' (T ℤ))).symm
  have hn : d ≠ 0 := by
    intro he
    have hi := (matrix_test (T ℝ)).mp hinj
    rw [hd, he, Int.cast_zero] at hi
    exact hi rfl
  filter_upwards [eventually_gt_atTop d.natAbs] with p hp
  intro _
  rw [matrix_test, hd]
  intro hz
  have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz)
  rw [Int.natAbs_natCast] at hdiv
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdiv)

end ABCHeight.Mixed
