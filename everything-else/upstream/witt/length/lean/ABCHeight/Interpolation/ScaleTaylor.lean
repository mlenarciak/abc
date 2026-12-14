import ABCHeight.Interpolation.HasseLift

/-! # Multiplicative Taylor coefficients -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def scaled : MP K →ₐ[K] MP (MP K) :=
  aeval fun i => C (X i : MP K) * (1 + X i)

lemma scaled_hasse (P : MP K) (b : Exp) :
    (scaled P).coeff b = hasse b P * monomial b 1 := by
  induction P using MvPolynomial.induction_on generalizing b with
  | C a =>
    rw [hasse_C, scaled, aeval_C]
    change (C (C a : MP K)).coeff b = _
    rw [coeff_C]
    split
    · rename_i h
      subst b
      simp
    · rw [zero_mul]
  | add P Q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      hasse_add, add_mul]
  | mul_X P i ih =>
    rw [hasse_mul_X, map_mul, show scaled (X i : MP K) = C (X i) * (1 + X i)
      from aeval_X _ _, ← mul_assoc, mul_comm _ (C _), mul_assoc,
      coeff_C_mul, mul_add, mul_one, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_mul_X', ih, mul_add, add_mul]
    congr 1
    · ring
    split
    · rename_i hi
      have he : (monomial b 1 : MP K) = monomial (b-Finsupp.single i 1) 1 * X i := by
        conv_rhs => rhs; rw [← pow_one (X i : MP K)]
        rw [← monomial_add_single, tsub_add_cancel_of_le (one_at hi)]
      rw [ih, he]
      ring
    · rw [zero_mul, mul_zero]

lemma encode_full {k : ℕ} {d : Exp} (hd : d.support ⊆ range k) :
    encode k (tailTuple d) = d := by
  ext i
  rw [encode_at, cut]
  split
  · rfl
  · rename_i hi
    exact (Finsupp.notMem_support_iff.mp (fun h => hi (mem_range.mp (hd h)))).symm

lemma scaled_monomial {k : ℕ} {e : Exp} (he : e.support ⊆ range k) (a : K) :
    scaled (monomial e a) = C (monomial e a) *
      ∏ i ∈ range k, (1 + X i : MP (MP K)) ^ e i := by
  rw [scaled, aeval_monomial, Finsupp.prod_of_support_subset e he]
  · change C (C a : MP K) * _ = _
    conv_rhs => rw [monomial_eq, Finsupp.prod_of_support_subset e he
      (fun i n => (X i : MP K)^n) (by simp)]
    simp only [mul_pow, prod_mul_distrib, map_mul, map_prod, map_pow, mul_assoc]
  · simp

def factor (k : ℕ) (e b : Exp) : ℕ := ∏ i ∈ range k, (e i).choose (b i)

lemma factor_restrict {k r : ℕ} {b : Exp} (hb : b.support ⊆ range k)
    (hkr : k ≤ r) (e : Exp) : factor k e b = factor r e b := by
  refine prod_subset (range_mono hkr) fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp (fun h => hi (hb h)), Nat.choose_zero_right]

lemma scaled_term {r k : ℕ} {e b : Exp} (he : e.support ⊆ range r)
    (hb : b.support ⊆ range k) (hkr : k ≤ r) (a : K) :
    hasse b (monomial e a) * monomial b 1 = C (factor k e b : K) * monomial e a := by
  rw [← scaled_hasse, scaled_monomial he, coeff_C_mul, factor_restrict hb hkr e]
  have hc := coeff_translate (K:=MP K) r (tailTuple e) (tailTuple b)
  rw [encode_full (hb.trans (range_mono hkr))] at hc
  change _ * (∏ i ∈ range r, (1 + X i : MP (MP K)) ^ tailTuple e i).coeff b = _
  rw [hc, factor, map_natCast, Nat.cast_prod, mul_comm]
  rfl

end ABCHeight.Interpolation
