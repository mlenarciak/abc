import ABCHeight.Descent.Normalized
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Changing the outer variable and specializing the least coefficient
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {K R σ : Type*} [CommRing K] [CommRing R]

def family : ZP σ K →+* Polynomial (MP σ K) :=
  specialize (C.comp MvPolynomial.C) X (fun i => C (MvPolynomial.X i))

def install (f : K →+* R) (x : σ → R[X]) : Polynomial (MP σ K) →+* R[X] :=
  eval₂RingHom (MvPolynomial.eval₂Hom (C.comp f) x) X

lemma install_family (f : K →+* R) (x : σ → R[X]) (P : ZP σ K) :
    install f x (family P) = specialize (C.comp f) X x P := by
  suffices (install f x).comp family = specialize (C.comp f) X x by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [install,family,specialize]
  cases i <;> simp [install,family,specialize,point]

lemma install_X (f : K →+* R) (x : σ → R[X]) : install f x X = X := by
  simp [install]

lemma install_const (f : K →+* R) (x : σ → R[X]) (b : K) :
    install f x (C (MvPolynomial.C b)) = C (f b) := by
  simp [install]

lemma install_zero (f : K →+* R) (x : σ → R[X]) (Q : Polynomial (MP σ K)) :
    eval 0 (install f x Q) =
       MvPolynomial.eval₂Hom f (fun i => eval 0 (x i)) (Q.coeff 0) := by
  let e := MvPolynomial.eval₂Hom f (fun i => eval 0 (x i))
  have hc : (evalRingHom 0).comp (MvPolynomial.eval₂Hom (C.comp f) x) = e := by
    apply MvPolynomial.ringHom_ext <;> simp [e]
  have h : (evalRingHom 0).comp (install f x) = e.comp (evalRingHom 0) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, install, coe_eval₂RingHom, eval₂_C, coe_evalRingHom, eval_C]
      exact DFunLike.congr_fun hc a
    simp [install]
  rw [coeff_zero_eq_eval_zero]
  exact DFunLike.congr_fun h Q

lemma family_injective : Function.Injective (family : ZP σ K → Polynomial (MP σ K)) := by
  let g : Polynomial (MP σ K) →+* ZP σ K :=
    eval₂RingHom (MvPolynomial.eval₂Hom MvPolynomial.C
         (fun i => MvPolynomial.X (some i))) (MvPolynomial.X none)
  have he : g.comp family = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [g,family,specialize]
    cases i <;> simp [g,family,specialize,point]
  exact Function.LeftInverse.injective (g:=g) fun x => DFunLike.congr_fun he x

lemma family_peak_ne (w : σ → ℕ) {P : MP σ K} (hn : P ≠ 0) :
    family (peak w P) ≠ 0 := by
  exact fun h => peak_nonzero w hn (family_injective (h.trans (map_zero family).symm))

end ABCHeight.Descent.Tangent
