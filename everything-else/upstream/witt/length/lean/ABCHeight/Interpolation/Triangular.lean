import ABCHeight.Interpolation.JetPolynomial

/-!
# The change to nonincreasing tuples

Dehomogenize the translation H(t) ↦ H(t)/(1−Bt) at B=1.
Use the polynomial substitution H_i = X_i · ∏_{j<i}(1+X_j).
This avoids introducing denominators or formal power series.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical Pointwise

/-- Suffix sums of the exponents. -/
def staircase (d : Exp) : Tuple :=
  fun i => ∑ j ∈ d.support, if i ≤ j then d j else 0

lemma staircase_step (d : Exp) (i : ℕ) :
    staircase d i = d i + staircase d (i+1) := by
  have h : (∑ j ∈ d.support, if i = j then d j else 0) = d i := by
    by_cases h : i ∈ d.support
    · simp [sum_ite_eq, h]
    · have h0 : d i = 0 := by simpa [Finsupp.mem_support_iff] using h
      simp [sum_ite_eq, h, h0]
  unfold staircase
  conv_rhs => lhs; rw [← h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

theorem staircase_injective : Function.Injective staircase := by
  intro d e h
  ext i
  have hd := staircase_step d i
  rw [h, staircase_step e i] at hd
  exact Nat.add_right_cancel hd.symm

private lemma below {j k : ℕ} (hj : j < k) :
    (range k).filter (fun i => i ≤ j) = range (j+1) := by
  ext i
  simp only [mem_filter, mem_range]
  omega

lemma staircase_size {k : ℕ} {d : Exp} (hd : d.support ⊆ range k) :
    size k (staircase d) = weight d := by
  unfold size staircase weight
  rw [sum_comm, Finsupp.weight_apply]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_filter, below (mem_range.mp (hd hj)), sum_const, card_range]
  simp [smul_eq_mul, mul_comm]

lemma staircase_shape {k L D : ℕ} {d : Exp} (hd : d.support ⊆ range k)
    (hu : weight d ≤ L) (hl : L ≤ weight d + D) :
    Shape k k L (L-D) 0 (staircase d) := by
  constructor
  · intro i hi
    refine sum_eq_zero fun j hj => ?_
    have := mem_range.mp (hd hj)
    exact ite_eq_right (by omega)
  · intro i j hij
    refine sum_le_sum fun u _ => ?_
    split_ifs <;> omega
  · exact fun _ _ => Nat.zero_le _
  · rw [staircase_size hd]
    exact hu
  · intro i hi
    rw [staircase_size hd, Nat.sub_self, zero_mul, add_zero]
    omega

variable {K : Type*} [CommRing K]

/-- At B=1, slot i of H/(1−Bt) is one plus the i+1 first slots of H. -/
def partialSums (i : ℕ) : MP K := 1 + ∑ j ∈ range (i+1), X j
def triangular (i : ℕ) : MP K := X i * ∏ j ∈ range i, (1 + X j)

private lemma telescoping (k : ℕ) :
    (1 + ∑ j ∈ range k, (triangular j : MP K)) =
      ∏ j ∈ range k, (1 + X j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← add_assoc, ih, prod_range_succ]
    unfold triangular
    ring

lemma triangular_sums (i : ℕ) :
    aeval (triangular (K:=K)) (partialSums i : MP K) =
      ∏ j ∈ range (i+1), (1 + X j : MP K) := by
  simp only [partialSums, map_add, map_one, map_sum, aeval_X]
  exact telescoping (i+1)

lemma triangular_preserves {P : MP K} {d : Exp}
    (hd : d ∈ (aeval (triangular (K:=K)) P : MP K).support) :
    ∃ e ∈ P.support, weight e ≤ weight d := by
  have h : aeval (triangular (K:=K)) P =
      ∑ e ∈ P.support, aeval (triangular (K:=K)) (monomial e (P.coeff e)) := by
    rw [← map_sum, ← P.as_sum]
  rw [h] at hd
  obtain ⟨e, he, ht⟩ := mem_biUnion.mp (support_sum hd)
  have heq : (aeval (triangular (K:=K)) (monomial e (P.coeff e)) : MP K) =
      monomial e (P.coeff e) *
      ∏ i ∈ e.support, (∏ j ∈ range i, (1 + X j)) ^ e i := by
    rw [aeval_monomial, monomial_eq]
    change C (P.coeff e) * (∏ i ∈ e.support, triangular i ^ e i) = _
    simp only [triangular, mul_pow, prod_mul_distrib, Finsupp.prod, mul_assoc]
  rw [heq] at ht
  obtain ⟨u, hu, v, _, huv⟩ := mem_add.mp (support_mul _ _ ht)
  rw [support_monomial, ite_eq_right (mem_support_iff.mp he)] at hu
  obtain rfl := mem_singleton.mp hu
  refine ⟨_, he, ?_⟩
  rw [← huv, map_add]
  exact Nat.le_add_right _ _


lemma staircase_prod (r : ℕ) {d : Exp} (hd : d.support ⊆ range r) :
    (∏ i ∈ d.support, (∏ j ∈ range (i+1), (1 + X j : MP K)) ^ d i) =
      ∏ j ∈ range r, (1 + X j : MP K) ^ staircase d j := by
  unfold staircase
  simp_rw [← prod_pow_eq_pow_sum]
  rw [prod_comm (s := range r)]
  refine prod_congr rfl fun i hi => ?_
  rw [← below (mem_range.mp (hd hi)), ← prod_pow, prod_filter]
  refine prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Coefficients of a finite supported polynomial, indexed by its exponent partitions. -/
def staircaseCoeff (P : MP K) (x : Tuple) : K :=
  P.coeff (Function.invFun staircase x)

lemma staircaseCoeff_apply (P : MP K) (x : Exp) :
    staircaseCoeff P (staircase x) = P.coeff x := by
  unfold staircaseCoeff
  rw [Function.leftInverse_invFun staircase_injective x]

theorem composed_eq (P : MP K) {r : ℕ}
    (hs : ∀ d ∈ P.support, d.support ⊆ range r) :
    aeval (triangular (K:=K)) (aeval (partialSums (K:=K)) P) =
      ∑ x ∈ P.support.image staircase, C (staircaseCoeff P x) *
         ∏ i ∈ range r, (1 + X i : MP K) ^ x i := by
  rw [sum_image staircase_injective.injOn]
  conv_lhs => pattern P; rw [P.as_sum]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [staircaseCoeff_apply, aeval_monomial]
  change aeval (triangular (K:=K))
    (C (P.coeff d) * ∏ i ∈ d.support, partialSums i ^ d i) = _
  rw [map_mul, aeval_C, map_prod]
  simp_rw [map_pow, triangular_sums]
  rw [staircase_prod r (hs d hd)]
  rfl

end ABCHeight.Interpolation
