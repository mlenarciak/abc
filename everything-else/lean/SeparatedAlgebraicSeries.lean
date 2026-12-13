import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
Finite steps for Rational values of algebraic series on two scales.

The specialization lemma starts at the cleared Cramer identity. Its
abstract differential operator is required to satisfy the product rule.
The algebraic Taylor expansion, analytic error estimates, existence of a
multiplier, and differential rank argument are written proofs.
-/

namespace SeparatedAlgebraicSeries

section Specialization

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {K : Type*} [Field K]
  (d : R → R) (D : M →+ M)
  (productRule : ∀ a : R, ∀ v : M, D (a • v) = d a • v + a • D v)
  (ev : R →+* K) (row : M →+ K)
  (evRule : ∀ a : R, ∀ v : M, row (a • v) = ev a * row v)

include productRule in
private theorem horizontal (U : M) (hU : D U = 0) (a : R) (r : ℕ) :
    D^[r] (a • U) = (d^[r] a) • U := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' d, ih, productRule, hU]
    simp

private theorem iterate_add (r : ℕ) (u v : M) : D^[r] (u+v) = D^[r] u + D^[r] v := by
  induction r generalizing u v with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply D _ u,
      Function.iterate_succ_apply D _ v, map_add, ih]

include productRule evRule in
private theorem killed (V : M) {a : R} {i r N : ℕ} (h : i+r ≤ N)
    (hj : ∀ j ≤ N, row (D^[j] V) = 0) : row (D^[r] (a • D^[i] V)) = 0 := by
  induction r generalizing a i with
  | zero =>
    simp only [Function.iterate_zero_apply, evRule, hj i (by omega), mul_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply, productRule, iterate_add, map_add,
      ih (a := d a) (i := i) (by omega), ← Function.iterate_succ_apply' D i V,
      ih (a := a) (i := i+1) (by omega), zero_add]

private theorem iterate_sum {ι : Type*} (s : Finset ι) (v : ι → M) (r : ℕ) :
    D^[r] (∑ i ∈ s, v i) = ∑ i ∈ s, D^[r] (v i) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply, map_sum]
    exact ih (fun i => D (v i))

include productRule evRule in
/-- If the evaluated row kills a long enough list of derivatives,
it kills a horizontal column even when the cleared minor vanishes
to order r at the evaluation point. -/
theorem specialize (U V : M) (hU : D U = 0) {b r N : ℕ} (G : R)
    (c : Fin b → R)
    (hCramer : G • U = ∑ i : Fin b, c i • D^[i.val] V)
    (hminor : ev (d^[r] G) ≠ 0) (hbound : b + r ≤ N+1)
    (hj : ∀ j ≤ N, row (D^[j] V) = 0) : row U = 0 := by
  apply (mul_eq_zero.mp (show ev (d^[r] G) * row U = 0 from ?_)).resolve_left hminor
  rw [← evRule, ← horizontal d D productRule U hU, hCramer, iterate_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact killed d D productRule ev row evRule V (by omega) hj

end Specialization

section Degree

open Polynomial

/-- Rational-root multiplicity at 1/q^m is limited by the leading
coefficient. The integer divisibility hypothesis is the Gauss lemma step. -/
theorem minor_bound {q : ℤ} {m r : ℕ} (hq : 0 < q)
    {G : ℤ[X]} (hG : G ≠ 0) (h : (C (q^m) * X - 1)^r ∣ G) :
    q^(m*r) ≤ |G.leadingCoeff| := by
  have hn : q^m ≠ 0 := pow_ne_zero m hq.ne'
  have hc : leadingCoeff (C (q^m) * X - 1) = q^m := by
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_C_mul_X]
    rw [degree_one, degree_C_mul_X hn]
    exact zero_lt_one
  have hd := leadingCoeff_dvd_leadingCoeff h
  rw [leadingCoeff_pow, hc, ← pow_mul] at hd
  apply Int.le_of_dvd (abs_pos.mpr (leadingCoeff_eq_zero.not.mpr hG))
  rcases le_total 0 G.leadingCoeff with h' | h'
  · rwa [abs_of_nonneg h']
  · rwa [abs_of_nonpos h', dvd_neg]

/-- The polynomial multiplier and the denominator of the evaluated
value together use at most the common q-adic clearing exponent. -/
theorem clearing_budget (n m L J : ℕ) (h : 10*m*L ≤ n) :
    2*L*m + J*n ≤ J*n + n/2 := by
  have hm : 10*(L*m) ≤ n := by linarith
  rw [mul_assoc]
  omega

end Degree

section Classification

variable {F : Type*} [Field F]

/-- At nonzero critical points of A X^u + B X^v, the equation for
the derivative is multiplied by X. These points have distinct values
when the exponents are coprime. -/
theorem critical_separation {A B x y : F} {u v : ℕ} (h : u.Coprime v)
    (huv : (u : F) ≠ (v : F)) (hA : A ≠ 0) (hB : B ≠ 0) (hy : y ≠ 0)
    (hx' : u * (A * x ^ u) + v * (B * x ^ v) = 0)
    (hy' : u * (A * y ^ u) + v * (B * y ^ v) = 0)
    (hv : A * x ^ u + B * x ^ v = A * y ^ u + B * y ^ v) : x = y := by
  have he : x ^ u = y ^ u := by
    apply mul_left_cancel₀ hA
    apply mul_left_cancel₀ (sub_ne_zero.mpr huv)
    linear_combination hx' - hy' - (v : F) * hv
  have hf : x ^ v = y ^ v := by
    rw [he] at hv
    exact mul_left_cancel₀ hB (add_left_cancel hv)
  apply (div_eq_one_iff_eq hy).mp
  apply (pow_eq_one_iff_of_coprime h).mp
  rw [div_pow, div_pow, he, hf, div_self (pow_ne_zero _ hy), div_self (pow_ne_zero _ hy)]
  exact ⟨rfl, rfl⟩

/-- Substitution in the second family after clearing the power of q.
Here t = q^(-n), x = q^(-m), w = y - z and c^k b x = e a^k t^k. -/
theorem two_term {a b c e t x w : F} {k : ℕ} (hc : c ≠ 0)
    (hw : c * w = a * t) (hx : c ^ k * (b * x) = e * (a ^ k * t ^ k)) :
    c * w + e * w ^ k = a * t + b * x := by
  rw [hw]
  congr 1
  apply mul_left_cancel₀ (pow_ne_zero k hc)
  rw [hx, mul_left_comm, ← mul_pow, hw, mul_pow]

end Classification

end SeparatedAlgebraicSeries

#print axioms SeparatedAlgebraicSeries.specialize
#print axioms SeparatedAlgebraicSeries.minor_bound
#print axioms SeparatedAlgebraicSeries.clearing_budget
#print axioms SeparatedAlgebraicSeries.critical_separation
#print axioms SeparatedAlgebraicSeries.two_term
