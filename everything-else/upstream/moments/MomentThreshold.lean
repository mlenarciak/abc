import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The exact two-moment threshold for a finite set with nonnegative weights. -/

namespace ABCHeight.RowMoment

open Finset

/-- The mask captures less than half of the mean for every finite distribution. -/
def BelowHalf (p M : ℝ) : Prop :=
  ∀ {I : Type} (s : Finset I) (w X U : I → ℝ),
    (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i) = 1 →
    (∀ i ∈ s, 0 ≤ X i) →
    (∑ i ∈ s, w i * X i) = 1 →
    (∑ i ∈ s, w i * (X i)^2) ≤ M →
    (∀ i ∈ s, 0 ≤ U i ∧ U i ≤ 1) →
    (∑ i ∈ s, w i * U i) ≤ p →
    2 * (∑ i ∈ s, w i * U i * X i) < 1

/-- The same argument gives the critical factor for an arbitrary second moment. -/
theorem moment_cost {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    {I : Type*} (s : Finset I) (w X U : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : (∑ i ∈ s, w i) = 1)
    (hX : (∑ i ∈ s, w i * X i) = 1)
    (hU : ∀ i ∈ s, 0 ≤ U i ∧ U i ≤ 1)
    (hU' : (∑ i ∈ s, w i * U i) ≤ p)
    (h : 1 ≤ 2 * (∑ i ∈ s, w i * U i * X i)) :
    1 ≤ 4 * p * (1-p) * (∑ i ∈ s, w i * (X i)^2) := by
  have hq : 0 < 1-p := by linarith
  have hgap : 0 ≤ 1-2*p := by linarith
  have hn : 0 ≤ 4*p^2*(1-p)^2*(∑ i ∈ s, w i * (X i)^2)
      - 4*p^2*(1-p)*(∑ i ∈ s, w i * X i)
      + p^2*(∑ i ∈ s, w i)
      + (1-2*p)*(∑ i ∈ s, w i * U i)
      - 4*p*(1-p)*(1-2*p)*(∑ i ∈ s, w i * U i * X i) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    have hu := hU i hi
    linear_combination
      mul_nonneg (hw i hi) (add_nonneg
        (mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg (2*p*(1-p)*X i-p)))
        (mul_nonneg hu.1 (sq_nonneg (2*p*(1-p)*X i-(1-p)))))
  apply le_of_mul_le_mul_left _ (show 0 < p * (1-p) by positivity)
  rw [hX,hw'] at hn
  linear_combination hn + (1-2*p) * hU' + (2*p*(1-p)*(1-2*p)) * h

theorem belowHalf_iff {p M : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) :
    BelowHalf p M ↔ 4*p*(1-p)*M < 1 := by
  have hq : 0 < 1-p := by linarith
  constructor
  · intro hs
    by_contra! h
    let w : Bool → ℝ := fun i => if i then p else 1-p
    let X : Bool → ℝ := fun i => 1/(2*w i)
    let U : Bool → ℝ := fun i => if i then 1 else 0
    have hw (i) : 0 < w i := by cases i <;> simp [w,hp,hq]
    have hX (i) : 0 ≤ X i := by unfold X; exact div_nonneg zero_le_one (by have := hw i; positivity)
    have hU (i) : 0 ≤ U i ∧ U i ≤ 1 := by cases i <;> simp [U]
    have he := hs univ w X U (fun i _ => (hw i).le) (by simp [w])
      (fun i _ => hX i) (by simp [X,w]; field_simp; ring)
      (by simp [X,w]; field_simp; linarith only [h])
      (fun i _ => hU i) (by simp [w,U])
    simp [w,U,X] at he
    field_simp at he
    linarith
  · intro h I s w X U hw hw' _ hX hM hU hU'
    by_contra! hcap
    exact h.not_ge ((moment_cost hp hp' s w X U hw hw' hX hU hU' hcap).trans
      (mul_le_mul_of_nonneg_left hM (by positivity)))

theorem eleven_in_120 : BelowHalf (11/120) 3 :=
  (belowHalf_iff (by norm_num) (by norm_num)).mpr (by norm_num)

#print axioms belowHalf_iff
#print axioms eleven_in_120

end ABCHeight.RowMoment
