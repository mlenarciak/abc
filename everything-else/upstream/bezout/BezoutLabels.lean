module

public import BezoutBound
import all ShiftScale
import DigitTransport.Bounds
import all OAI.NumberTheory.ABC.Effective.Rational.Replacement

@[expose] public section
noncomputable section

namespace ABCHeight.Shift.Setup
open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport
open Real ABC.Rational Probes ABC.Effective.Rational MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

open Spare

/-- Bézout coordinates at the target, with an independent, nonzero scale
at each replacement. The same two auxiliary polynomials work everywhere. -/
theorem bezout_labels (C : Setup) :
    ∃ (r : Record C.param C.t) (U V L : MvPolynomial C.param.Axis ℤ)
      (z : C.Label → C.param.Axis → ℤ),
      z none = r.z ∧
      (∀ i, IsLabel (digitForm r.c) (z i)) ∧
      (∀ ℓ : C.primes, ∀ j, (z (some ℓ) j : ZMod (ℓ.val ^ C.s)) = z none j) ∧
      (∀ ℓ : C.primes, ∀ j, |(z (some ℓ) j : ℝ)| ≤ exp (C.X ^ 5)) ∧
      U.totalDegree ≤ C.k + 1 ∧ V.totalDegree ≤ C.k + 1 ∧ L.totalDegree ≤ 1 ∧
      eval r.z L = 1 ∧
      (∀ i, eval (z i) L = eval (z i) (U * (digitForm r.c).a 0 + V * (digitForm r.c).a 1)) ∧
      (∀ i, eval (z i) L ≠ 0) := by
  obtain ⟨r, hr, hu⟩ := extended C.param C.t
  have hm (ℓ : C.primes) : 1 < ℓ.val ^ C.s :=
    one_lt_pow₀ (C.prime ℓ).one_lt (NeZero.ne _)
  choose y label cong cost using fun ℓ : C.primes =>
    replace_label r (hm ℓ) (one_le_pow₀ C.one_le_X) (C.modulus_bound ℓ)
  let f := scalePoly r.c
  let z (i : C.Label) : C.param.Axis → ℤ :=
    i.elim r.z (fun ℓ => patch (y ℓ) (eval (y ℓ) f))
  have hz (ℓ : C.primes) (j : C.param.Axis) :
      (z (some ℓ) j : ZMod (ℓ.val ^ C.s)) = r.z j :=
    patch_cong r (y ℓ) (cong ℓ) hu hr j
  refine ⟨r, aux C.param 0, -aux C.param 1, X (scalePos C.param), z, rfl,
    ?_, hz, ?_, Digits.degree _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | ℓ)
    · exact target_label r
    · exact patch_label r _ _ (label ℓ)
  · exact fun ℓ => patch_bound C r.c (y ℓ) (cost ℓ)
  · rw [totalDegree_neg]
    exact Digits.degree _ _
  · exact (totalDegree_X _).le
  · rw [eval_X,hr]
  · intro i
    rw [eval_X,neg_mul,← sub_eq_add_neg]
    change z i (scalePos C.param) = eval (z i) f
    cases i with
    | none => exact hr.trans hu.symm
    | some ℓ =>
      exact (Function.update_self _ _ _).trans (patch_poly r (y ℓ) _).symm
  · intro i
    rw [eval_X]
    cases i with
    | none => exact ne_of_eq_of_ne hr one_ne_zero
    | some ℓ =>
      intro he
      have hh := hz ℓ (scalePos C.param)
      let : Fact (1 < ℓ.val ^ C.s) := ⟨hm ℓ⟩
      rw [he,hr,Int.cast_zero,Int.cast_one] at hh
      exact zero_ne_one hh

#print axioms bezout_labels

end ABCHeight.Shift.Setup
