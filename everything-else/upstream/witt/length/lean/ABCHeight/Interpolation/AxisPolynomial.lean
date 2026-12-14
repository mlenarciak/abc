import ABCHeight.Interpolation.JetPolynomial
import ABCHeight.Interpolation.Diagonal

/-! # A single diagonal at B=1 -/

noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def tailTuple (x : Exp) : Tuple := x

theorem tail_injective : Function.Injective tailTuple := by
  intro d e h
  exact Finsupp.ext (fun i => congrFun h i)

def shiftOne (i j : ℕ) : MP K := if j = i then 1 + X i else X j

lemma map_remove (i : ℕ) (d : Exp) (a : K) :
    aeval (shiftOne (K:=K) i) (monomial (d.erase i) a) = monomial (d.erase i) a := by
  rw [aeval_monomial]
  conv_rhs => rw [monomial_eq]
  change C a * _ = _
  congr 1
  unfold Finsupp.prod
  refine prod_congr rfl fun j hj => ?_
  rw [Finsupp.support_erase] at hj
  change (shiftOne i j : MP K) ^ _ = _
  rw [shiftOne, ite_eq_right (mem_erase.mp hj).1]

lemma degree_remove (i : ℕ) (d : Exp) (a : K) :
    degreeOf i (monomial (d.erase i) a) = 0 := by
  rw [monomial_eq]
  refine Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans ?_)
  refine (degreeOf_prod_le _ _ _).trans ?_
  refine le_of_eq (sum_eq_zero fun j hj => ?_)
  rw [Finsupp.support_erase] at hj
  exact degreeOf_X_pow_of_ne _ (mem_erase.mp hj).1.symm

lemma coeff_single_shift (i : ℕ) (d e : Exp) (a : K) (j : ℕ) :
    (aeval (shiftOne (K:=K) i) (monomial d a)).coeff
      (e.erase i + Finsupp.single i j) =
    if d.erase i = e.erase i then a * ((d i).choose j : K) else 0 := by
  have h : monomial d a = monomial (d.erase i) a * X i ^ d i := by
    rw [← monomial_add_single, Finsupp.erase_add_single]
  rw [h, map_mul, map_pow, aeval_X, map_remove, shiftOne, ite_eq_left rfl,
    coeff_one_add_X_pow (degree_remove _ _ _) Finsupp.erase_same, coeff_monomial]
  split <;> simp

lemma tail_erase (i : ℕ) (d : Exp) : tailTuple (d.erase i) = put i (tailTuple d) 0 := by
  funext j
  exact Finsupp.erase_apply

def tailCoeff (P : MP K) (x : Tuple) : K :=
  P.coeff (Function.invFun tailTuple x)

lemma tailCoeff_apply (P : MP K) (d : Exp) : tailCoeff P (tailTuple d) = P.coeff d := by
  unfold tailCoeff
  rw [Function.leftInverse_invFun tail_injective d]

theorem coeff_axis (i : ℕ) (P : MP K) (e : Exp) (j : ℕ) :
    (aeval (shiftOne (K:=K) i) P).coeff (e.erase i + Finsupp.single i j) =
      axisJet (P.support.image tailTuple) (tailCoeff P) i (tailTuple e) j := by
  conv_lhs => pattern P; rw [P.as_sum]
  rw [map_sum, coeff_sum]
  unfold axisJet moment axis
  rw [sum_filter, sum_image tail_injective.injOn]
  refine sum_congr rfl fun d _ => ?_
  rw [coeff_single_shift, tailCoeff_apply, ← tail_erase, ← tail_erase,
    tail_injective.eq_iff]
  by_cases heq : d.erase i = e.erase i <;> simp only [tailTuple, heq, ite_true, ite_false]

end ABCHeight.Interpolation
