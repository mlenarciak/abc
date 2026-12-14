import ABCHeight.Descent.Labels
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Scalar coefficient polynomials and multiplicities

Coefficient extraction in the auxiliary variables commutes with
composition in the amplitude by any scalar polynomial.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

def scalar (d : σ →₀ ℕ) (Q : Polynomial (MP σ F)) : F[X] :=
  Q.sum fun i A => monomial i (A.coeff d)

lemma scalar_coeff (d : σ →₀ ℕ) (Q : Polynomial (MP σ F)) (n : ℕ) :
    (scalar d Q).coeff n = (Q.coeff n).coeff d := by
  rw [scalar,coeff_sum,sum_def]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  next h =>
    rw [notMem_support_iff.mp h]
    simp

lemma scalar_degree (d : σ →₀ ℕ) (Q : Polynomial (MP σ F)) :
    (scalar d Q).natDegree ≤ Q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [scalar_coeff,coeff_eq_zero_of_natDegree_lt hn]
  simp

lemma scalar_add (d : σ →₀ ℕ) (Q R : Polynomial (MP σ F)) :
    scalar d (Q+R) = scalar d Q + scalar d R := by
  ext n
  rw [coeff_add,scalar_coeff,scalar_coeff,scalar_coeff,coeff_add]
  simp

lemma scalar_separated (d : σ →₀ ℕ) (A : MP σ F) (p : F[X]) :
    scalar d (C A * p.map MvPolynomial.C) = C (A.coeff d) * p := by
  ext n
  rw [scalar_coeff,coeff_C_mul,coeff_C_mul,coeff_map,mul_comm A,MvPolynomial.coeff_C_mul,
      mul_comm]

lemma scalar_comp (d : σ →₀ ℕ) (Q : Polynomial (MP σ F)) (p : F[X]) :
    scalar d (Q.comp (p.map MvPolynomial.C)) = (scalar d Q).comp p := by
  induction Q using Polynomial.induction_on' with
  | add A B ha hb => rw [add_comp,scalar_add,scalar_add,add_comp,ha,hb]
  | monomial n A =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,← Polynomial.map_pow,scalar_separated]
    have he : scalar d (C A * X ^ n) = C (A.coeff d) * X^n := by
      simpa only [Polynomial.map_pow,Polynomial.map_X] using scalar_separated d A (X^n)
    rw [he,mul_comp,C_comp,X_pow_comp]

lemma first_shift_coeff {Q : F[X]} (hq : Q ≠ 0) (c : F) :
    (Q.comp (X+C c)).coeff (rootMultiplicity c Q) ≠ 0 := by
  obtain ⟨R,hr,hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hq c
  rw [dvd_iff_isRoot, IsRoot.def] at hn
  have he : Q.comp (X+C c) = X^(rootMultiplicity c Q) * R.comp (X+C c) := by
    exact (congrArg (fun P => Polynomial.comp P (X+C c)) hr).trans
      (by rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right])
  have ht := coeff_X_pow_mul (R.comp (X+C c)) (rootMultiplicity c Q) 0
  rw [zero_add,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add] at ht
  rw [he,ht]
  exact hn

end ABCHeight.Descent.Tangent
