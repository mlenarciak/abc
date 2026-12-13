import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
A single translation separates the polynomial and exponential rows of the
interpolation matrix. We work over an arbitrary integral domain and in an
arbitrary set of variables. The shift acts as translation by one after
restriction to a line through the universal point.
-/

namespace MixedRows
open Polynomial
noncomputable section

variable {R ι : Type*} [CommRing R] [IsDomain R]

theorem univariate (F G : R[X]) (a : R) (ha : a ≠ 1)
    (h : taylor 1 F * G = C a * F * taylor 1 G) :
    F = 0 ∨ G = 0 := by
  by_contra! hne
  have ht := congrArg leadingCoeff h
  simp only [leadingCoeff_mul, leadingCoeff_taylor, leadingCoeff_C, mul_assoc] at ht
  have hfg : F.leadingCoeff * G.leadingCoeff ≠ 0 :=
    mul_ne_zero (mt leadingCoeff_eq_zero.mp hne.1) (mt leadingCoeff_eq_zero.mp hne.2)
  exact ha ((mul_eq_right₀ hfg).mp ht.symm)

def shift (w : ι → R) : MvPolynomial ι R →+* MvPolynomial ι R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.C (w i))

def line (w : ι → R) : MvPolynomial ι R →+* Polynomial (MvPolynomial ι R) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (w i)) * X)

omit [IsDomain R] in
theorem line_zero (w : ι → R) (F : MvPolynomial ι R) :
    (line w F).eval 0 = F := by
  have h : (evalRingHom 0).comp (line w) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      simp [line]
    · intro i
      simp [line]
  exact DFunLike.congr_fun h F

omit [IsDomain R] in
theorem line_shift (w : ι → R) (F : MvPolynomial ι R) :
    line w (shift w F) = taylor 1 (line w F) := by
  have h : (line w).comp (shift w) = (taylorAlgHom 1).toRingHom.comp (line w) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      simp [line, shift]
    · intro i
      simp [line, shift, taylor_mul]
      ring
  exact DFunLike.congr_fun h F

/-- If the translated determinant vanishes identically, one polynomial vanishes. -/
theorem elimination (w : ι → R) (F G : MvPolynomial ι R) (a : R) (ha : a ≠ 1)
    (h : shift w F * G = MvPolynomial.C a * F * shift w G) :
    F = 0 ∨ G = 0 := by
  have ht := congrArg (line w) h
  rw [map_mul, map_mul, map_mul, line_shift, line_shift] at ht
  have ha' : (MvPolynomial.C a : MvPolynomial ι R) ≠ 1 := by
    rw [← map_one (MvPolynomial.C : R →+* MvPolynomial ι R)]
    exact (MvPolynomial.C_injective ι R).ne ha
  have hc : line w (MvPolynomial.C a) = C (MvPolynomial.C a) :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [hc] at ht
  rcases univariate _ _ _ ha' ht with hf | hg
  · left
    rw [← line_zero w F, hf, eval_zero]
  · right
    rw [← line_zero w G, hg, eval_zero]

/-- Only three ordinary interpolation tests are needed for joint separation.
Here the base points are arbitrary. A weighted-degree lemma supplies the
three injectivity hypotheses on the strip. -/
theorem separated {J : Type*} (p : J → ι → R) (w : ι → R) (F G : MvPolynomial ι R)
    (a : R) (ha : a ≠ 1) (E : J → R) (hE : ∀ j, E j ≠ 0)
    (hf : (∀ j, MvPolynomial.eval (p j) F = 0) → F = 0)
    (hg : (∀ j, MvPolynomial.eval (p j) G = 0) → G = 0)
    (hj : (∀ j, MvPolynomial.eval (p j)
        (shift w F * G - MvPolynomial.C a * F * shift w G) = 0) →
      shift w F * G - MvPolynomial.C a * F * shift w G = 0)
    (base : ∀ j, MvPolynomial.eval (p j) F + E j * MvPolynomial.eval (p j) G = 0)
    (other : ∀ j, MvPolynomial.eval (p j) (shift w F) +
        a * E j * MvPolynomial.eval (p j) (shift w G) = 0) :
    F = 0 ∧ G = 0 := by
  have h : shift w F * G = MvPolynomial.C a * F * shift w G := by
    apply sub_eq_zero.mp
    apply hj
    intro j
    rw [map_sub, map_mul, map_mul, map_mul, MvPolynomial.eval_C,
      eq_neg_of_add_eq_zero_left (base j), eq_neg_of_add_eq_zero_left (other j)]
    ring
  rcases elimination w F G a ha h with hu | hu
  · refine ⟨hu, hg (fun j => ?_)⟩
    have ht := base j
    rw [hu, map_zero, zero_add] at ht
    exact (mul_eq_zero.mp ht).resolve_left (hE j)
  · refine ⟨hf (fun j => ?_), hu⟩
    simpa [hu] using base j

end
end MixedRows
