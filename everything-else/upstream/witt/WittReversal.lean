import WittLayers
import WittOrder
import Mathlib.Data.Finset.Max

/-!
# Bounding a weighted degree by reversal in one variable

A polynomial whose reversed scaling extends across zero has no terms
beyond the reversing weight. Infinitude of the field lets us test the
extension separately on each line.
-/

noncomputable section

open Finset Polynomial
namespace ABCHeight.WittArc

variable {k : Type*} [Field k] {p b D : ℕ}

private def reverseAt (p D : ℕ) (Q : MP k) (v : ℕ → k) : k[X] :=
  ∑ e ∈ Q.support, C (Q.coeff e * ∏ j ∈ e.support, v j ^ e j) * X^(D-wt p e)

private theorem reverseAt_zero (Q : MP k) (v : ℕ → k)
    (hD : ∀ e ∈ Q.support, wt p e ≤ D) :
    (reverseAt p D Q v).eval 0 = MvPolynomial.eval v (layer p Q D) := by
  classical
  rw [reverseAt, eval_finsetSum, layer, selectTerms, map_sum, sum_filter]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, MvPolynomial.eval_monomial, Finsupp.prod]
  split
  next h => rw [h, Nat.sub_self, pow_zero, mul_one]
  next h => rw [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne (hD e he) h)).ne', mul_zero]

private theorem reverseAt_eval (Q : MP k) (v : ℕ → k)
    (hD : ∀ e ∈ Q.support, wt p e ≤ D) {t : k} (ht : t ≠ 0) :
    (reverseAt p D Q v).eval t =
      t^D * MvPolynomial.eval (fun j => t⁻¹^(p^j) * v j) Q := by
  rw [reverseAt, eval_finsetSum, MvPolynomial.eval_eq, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X]
  simp_rw [mul_pow, ← pow_mul, prod_mul_distrib, prod_pow_eq_pow_sum]
  have hw : (∑ j ∈ e.support, p^j * e j) = wt p e := rfl
  rw [hw, inv_pow]
  have hc : t^D * (t^wt p e)⁻¹ = t^(D-wt p e) := by
    rw [← pow_sub₀ _ ht (hD e he)]
  conv_rhs => rw [mul_left_comm _ (Q.coeff e), ← mul_assoc _ _ (∏ j ∈ _, _), hc]
  ring

theorem degree_by_reversal [Infinite k] {Q : MP k}
    (hre : ∀ v : ℕ → k, ∃ P : k[X], ∀ t : k, t ≠ 0 →
      P.eval t = t^b * MvPolynomial.eval (fun j => t⁻¹^(p^j) * v j) Q) :
    ∀ d ∈ Q.support, wt p d ≤ b := by
  intro d hd
  obtain ⟨e, he, hD⟩ := Q.support.exists_max_image (wt p) ⟨d, hd⟩
  let D := wt p e
  apply (hD d hd).trans
  by_contra! hgt
  have ht : layer p Q D = 0 := by
    apply MvPolynomial.funext
    intro v
    obtain ⟨P, hp⟩ := hre v
    have hh : reverseAt p D Q v = X^(D-b) * P := by
      apply eq_on_chart (a := 1) (g := 1) eval_one eval_one
      intro t ht _ _
      rw [reverseAt_eval Q v hD ht, eval_mul, eval_pow, eval_X, hp t ht,
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]
    rw [← reverseAt_zero Q v hD, hh, eval_mul, eval_pow, eval_X,
      zero_pow (Nat.sub_pos_of_lt hgt).ne', zero_mul, map_zero]
  have hm : e ∈ (layer p Q D).support := (mem_layer _ _ _ _).mpr ⟨he, rfl⟩
  rw [ht, MvPolynomial.support_zero] at hm
  exact notMem_empty _ hm

end ABCHeight.WittArc
