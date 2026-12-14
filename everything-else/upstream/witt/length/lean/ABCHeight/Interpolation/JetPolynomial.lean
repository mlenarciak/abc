import ABCHeight.Interpolation.Partition
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight

/-! # The sparse Taylor formula in Mathlib's multivariate polynomial ring -/

noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

abbrev Exp := ℕ →₀ ℕ
abbrev MP (K : Type*) [CommRing K] := MvPolynomial ℕ K

def encode (k : ℕ) (x : Tuple) : Exp := ∑ i ∈ range k, Finsupp.single i (x i)
def weight : Exp →+ ℕ := Finsupp.weight fun i : ℕ => i+1

lemma encode_weight (k : ℕ) (x : Tuple) : weight (encode k x) = wt k x := by
  unfold weight encode wt
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finsupp.weight_single, smul_eq_mul, mul_comm]

lemma encode_step (k : ℕ) (x : Tuple) :
    encode (k+1) x = encode k x + Finsupp.single k (x k) :=
  sum_range_succ _ k

lemma encode_at (k : ℕ) (x : Tuple) (i : ℕ) :
    encode k x i = cut k x i := by
  induction k with
  | zero => simp [encode, cut]
  | succ k ih =>
    rw [encode_step, Finsupp.add_apply, ih]
    by_cases h : i = k
    · subst i; simp [cut]
    · rw [Finsupp.single_eq_of_ne h, add_zero]
      simp only [cut, show i < k+1 ↔ i < k by omega]

variable {K : Type*} [CommRing K]

private lemma coeff_succ_at {p : MP K} {d : Exp} {k : ℕ}
    (j : ℕ) :
    (p * X k).coeff (d + Finsupp.single k (j+1)) =
      p.coeff (d + Finsupp.single k j) := by
  rw [Finsupp.single_add, ← add_assoc, coeff_mul_X]

lemma coeff_one_add_X_pow {p : MP K} {d : Exp} {k : ℕ}
    (h : degreeOf k p = 0) (hd : d k = 0) (n j : ℕ) :
    (p * (1 + X k)^n).coeff (d + Finsupp.single k j) =
      p.coeff d * (n.choose j : K) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      have hz : d + Finsupp.single k (j+1) ∉ p.support := by
        intro hmem
        have hle := monomial_le_degreeOf k hmem
        rw [h, Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      rw [pow_zero, mul_one, notMem_support_iff.mp hz]
      simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_add, mul_one]
    cases j with
    | zero =>
      have hz : k ∉ d.support := by simpa [Finsupp.mem_support_iff] using hd
      have hb := ih 0
      rw [Finsupp.single_zero, add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X', ite_eq_right hz, add_zero]
      simpa using hb
    | succ j =>
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_succ_at, ih, ih, Nat.choose_succ_succ, Nat.cast_add, mul_add,
        add_comm]

lemma coeff_translate (k : ℕ) (x d : Tuple) :
    (∏ i ∈ range k, (1 + X i : MP K) ^ x i).coeff (encode k d) =
      ∏ i ∈ range k, ((x i).choose (d i) : K) := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    have h : degreeOf k (∏ i ∈ range k, (1 + X i : MP K)^x i) = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_prod_le _ _ _).trans ?_)
      refine le_of_eq (sum_eq_zero fun i hi => ?_)
      refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
      have h0 := degreeOf_add_le k (1 : MP K) (X i)
      rw [degreeOf_one, degreeOf_X_of_ne (mem_range.mp hi).ne'] at h0
      rw [Nat.eq_zero_of_le_zero h0, mul_zero]
    rw [prod_range_succ, prod_range_succ, encode_step, coeff_one_add_X_pow h, ih]
    rw [encode_at, cut, ite_eq_right (lt_irrefl _)]

theorem jet_coeff (k : ℕ) (s : Finset Tuple) (c : Tuple → K) (d : Tuple) :
    (∑ x ∈ s, C (c x) * ∏ i ∈ range k, (1 + X i : MP K) ^ x i).coeff
      (encode k d) = jet k s c d := by
  unfold jet
  rw [coeff_sum]
  exact sum_congr rfl fun x _ => by rw [coeff_C_mul, coeff_translate]

end ABCHeight.Interpolation
