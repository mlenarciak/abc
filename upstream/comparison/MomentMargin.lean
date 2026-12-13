import Mathlib

/-!
A quantitative commutator margin from second and fourth moments.
This file is independent of the pinned project graph. It verifies
the scalar estimate in the polarization chapter, not polarization itself.

For a real unit vector v, set uᵢ = (Av)ᵢ². A deleted row has charge 1/2
and a surviving row has charge αᵢ/(q-1). The two original moment bounds
are Σuᵢ = n and Σuᵢ² ≤ 3n.
-/

namespace ABCHeight.PolarMargin

open Finset Real

private theorem certificate {u t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    6 * (u - 1) + (3 - u ^ 2) ≤
      2 * √6 * ((1 - 2*t)*u - (3 - √6) + 6*t) := by
  have sq : (√6)^2 = (6 : ℝ) := sq_sqrt (by norm_num)
  have ht0 : 0 ≤ t * (1-t) := mul_nonneg ht (sub_nonneg.mpr ht')
  nlinarith only [sq, sq_nonneg (u-3+√6-2*√6*t),
    mul_nonneg (sq_nonneg (√6)) ht0]

/-- Sharp lower affine support at the critical scalar moment threshold. -/
theorem affine {ι : Type*} [Fintype ι] (u t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hu : ∑ i, u i = Fintype.card ι)
    (hu' : ∑ i, (u i)^2 ≤ 3 * Fintype.card ι) :
    (3 - √6) * Fintype.card ι - 6 * ∑ i, t i ≤
      ∑ i, (1 - 2 * t i) * u i := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => certificate (u := u i) (ht i) (ht' i))
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hu] at hs
  have hp : (0 : ℝ) < 2 * √6 := by positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hs, hu']

/-- A positive quadratic form on every unit vector when ξ < (3-√6)/12. -/
theorem positive {ι : Type*} [Fintype ι] [Nonempty ι] (u t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hu : ∑ i, u i = Fintype.card ι)
    (hu' : ∑ i, (u i)^2 ≤ 3 * Fintype.card ι)
    {ξ : ℝ} (hξ : ξ < (3 - √6) / 12)
    (he : ∑ i, t i ≤ 2 * ξ * Fintype.card ι) :
    0 < ∑ i, (1 - 2 * t i) * u i := by
  refine lt_of_lt_of_le ?_ (affine u t ht ht' hu hu')
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  linarith only [he, mul_lt_mul_of_pos_right hξ hn]

/-- The filtration pays q degrees per lost row. -/
theorem charges {n q a d ξ : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (he : d ≤ q * (ξ * n - a)) :
    a/2 + d/(q-1) ≤ 2 * ξ * n := by
  have hp : 0 < q - 1 := by linarith
  have h : 0 ≤ ξ*n-a := nonneg_of_mul_nonneg_right (hd.trans he) (by linarith)
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hq) h,
    mul_nonneg ha hp.le]

theorem original : (1:ℝ)/10000 < (3 - √6)/12 := by
  nlinarith only [show (√6)^2 = (6:ℝ) from sq_sqrt (by norm_num)]


/-- Retaining q instead of replacing q/(q-1) by 2 doubles the limiting range. -/
theorem critical {ι : Type*} [Fintype ι] [Nonempty ι] (u t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (hu : ∑ i, u i = Fintype.card ι)
    (hu' : ∑ i, (u i)^2 ≤ 3 * Fintype.card ι)
    {ξ a d q : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a)
    (he : d ≤ q * (ξ * Fintype.card ι - a))
    (hcost : ∑ i, t i = a/2 + d/(q-1))
    (hξ : ξ < (q-1)/q * ((3 - √6) / 6)) :
    0 < ∑ i, (1 - 2 * t i) * u i := by
  refine lt_of_lt_of_le ?_ (affine u t ht ht' hu hu')
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < q - 1 := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hξ' : 6 * q * ξ < (q - 1) * (3 - √6) := by
    field_simp at hξ
    linarith only [hξ]
  rw [hcost]
  field_simp
  nlinarith only [he, mul_lt_mul_of_pos_right hξ' hn,
    mul_nonneg ha hq0.le, ha]

/-- At these scalar moments the quadratic form can vanish at the boundary. -/
theorem boundary :
    let a : ℝ := (3 - √6) / 6
    let x : ℝ := 3 - √6
    let y : ℝ := 3 + √6
    0 < a ∧ a < 1 ∧ 0 < x ∧ 0 < y ∧
    (1-a)*x + a*y = 1 ∧ (1-a)*x^2 + a*y^2 = 3 ∧ (1-a)*x - a*y = 0 := by
  have sq : (√6)^2 = (6 : ℝ) := sq_sqrt (by norm_num)
  dsimp only
  constructor
  · nlinarith only [sq]
  constructor
  · nlinarith only [sq]
  constructor
  · nlinarith only [sq]
  constructor
  · positivity
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [sq]

/-- A convenient numerical value within the range of the shifted construction. -/
theorem nine_percent {q : ℝ} (hq : 1000 ≤ q) :
    (9 : ℝ)/100 < (q-1)/q * ((3 - √6) / 6) := by
  have sq : (√6)^2 = (6 : ℝ) := sq_sqrt (by norm_num)
  have hlo : (9 : ℝ)/100 < 999/1000 * ((3 - √6) / 6) := by nlinarith only [sq]
  refine hlo.trans_le (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [le_div_iff₀ (by linarith : 0 < q)]
    linarith
  · nlinarith only [sq]

end ABCHeight.PolarMargin
