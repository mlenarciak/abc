import ABCHeight.Descent.Collect
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Geometric nodes separate multivariate polynomials

For any finite set of distinct powers, taking the nodes 1,t,t²,...
reduces the desired symbolic linear solve to interpolation at t^w.
One transcendental t suffices over any integral domain.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {K L σ τ : Type*} [CommRing K] [Field L]

lemma geometric_linear [DecidableEq σ] (s : Finset σ) (w : σ → ℕ)
    (hw : Function.Injective w) (t : L) (ht : Function.Injective (fun n : ℕ => t^n))
    (v : σ → L) :
    ∃ (m : ℕ) (u a : Fin m → L), (∀ j, u j ≠ 0) ∧
       ∀ i ∈ s, (∑ j, a j * (u j)^w i) = v i := by
  let P := Lagrange.interpolate s (fun i => t^w i) v
  have ht0 : t ≠ 0 := by
    intro h
    have hh := ht (a₁:=1) (a₂:=2) (by simp [h])
    exact absurd hh (by decide)
  refine ⟨P.natDegree+1, fun j => t^j.val, fun j => P.coeff j, fun j => pow_ne_zero _ ht0, ?_⟩
  intro i hi
  have h : eval (t^w i) P = v i :=
    Lagrange.eval_interpolate_at_node v (ht.comp hw).injOn hi
  rw [← h,eval_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul,← pow_mul,Nat.mul_comm]

def momentMap [Fintype τ] (w : σ → ℕ) (f : K →+* L)
    (u : τ → L) : MP σ K[X] →+* MP τ L[X] :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (mapRingHom f)) fun i =>
    ∑ j, MvPolynomial.X j * MvPolynomial.C (C (u j ^ w i))

lemma moment_eval [Fintype τ] (w : σ → ℕ) (f : K →+* L)
    (u a : τ → L) (P : MP σ K[X]) :
    MvPolynomial.eval (fun j => C (a j)) (momentMap w f u P) =
    MvPolynomial.eval₂Hom (mapRingHom f) (fun i => C (∑ j, a j * u j ^ w i)) P := by
  suffices (MvPolynomial.eval (fun j => C (a j))).comp (momentMap w f u) =
      MvPolynomial.eval₂Hom (mapRingHom f) (fun i => C (∑ j, a j * u j ^ w i)) by
    exact DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext <;> simp [momentMap]

abbrev Auxiliary (σ K : Type*) [CommRing K] [IsDomain K] :=
  FractionRing (Polynomial (MP σ K))

variable [IsDomain K]

def liftCoeff : MP σ K →+* Auxiliary σ K :=
  (algebraMap (Polynomial (MP σ K)) (Auxiliary σ K)).comp C

lemma liftCoeff_inj : Function.Injective (liftCoeff (σ:=σ) (K:=K)) :=
  (IsFractionRing.injective (Polynomial (MP σ K)) (Auxiliary σ K)).comp C_injective

theorem moment_nonzero (w : σ → ℕ) (hw : Function.Injective w)
    {P : MP σ K[X]} (hp : P ≠ 0) :
    ∃ (m : ℕ) (u : Fin m → Auxiliary σ K), (∀ j, u j ≠ 0) ∧
      momentMap w (liftCoeff.comp MvPolynomial.C) u P ≠ 0 := by
  classical
  let g := algebraMap (Polynomial (MP σ K)) (Auxiliary σ K)
  have ht : Function.Injective (fun n : ℕ => (g X)^n) := by
    intro i j h
    simp only [← map_pow] at h
    have he := (IsFractionRing.injective _ _) h
    simpa only [natDegree_X_pow] using congrArg natDegree he
  let v (i : σ) : Auxiliary σ K := liftCoeff (MvPolynomial.X i)
  obtain ⟨m,u,a,hu,ha⟩ := geometric_linear P.vars w hw _ ht v
  refine ⟨m,u,hu,?_⟩
  intro he
  have hz := moment_eval w (liftCoeff.comp MvPolynomial.C) u a P
  rw [he,map_zero,MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => congrArg C (ha i hi)) rfl] at hz
  change 0 = MvPolynomial.eval₂Hom (mapRingHom (liftCoeff.comp MvPolynomial.C))
      (fun i => C (liftCoeff (MvPolynomial.X i))) P at hz
  rw [realize] at hz
  have h0 := Polynomial.map_injective _ liftCoeff_inj (hz.symm.trans (Polynomial.map_zero _).symm)
  exact hp ((extrude_collect P).symm.trans (by rw [h0,map_zero]))

end ABCHeight.Descent.Tangent
