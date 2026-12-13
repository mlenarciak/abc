module
public import MixedCross
public import OAI.NumberTheory.ABC.Polar.Moments
public import Mathlib.Tactic.LinearCombination

/-! Strict positivity on each low layer from the two input moments. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Mixed.Row
open Finset Fintype OAI.NumberTheory.ABC.Polar

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C]
variable {A : I → J → ℤ} {r : ℕ}

def quad (A : I → J → ℤ) (r : ℕ) (m : Mon (I × C)) (v : J → ℝ) :=
  ∑ i, ((r : ℝ) - 2 * occ m i) * (∑ j, (A i j : ℝ) * v j)^2

theorem quad_pos [Nonempty I] (hA : Moments A) (hr : 0 < r)
    {m : Mon (I × C)} (hm : safe r m) (hD : 100 * wt (fun _ => 1) m ≤ card I * r)
    {v : J → ℝ} (hv : v ≠ 0) : 0 < quad A r m v := by
  let z i := ∑ j, (A i j : ℝ) * v j
  let b := ∑ j, (v j)^2
  have hb : 0 < b := by
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hz
      exact hv (funext hz)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
  have hsum : 10 * r * b * (∑ i, z i ^ 2) - r * (∑ i, z i ^ 4) -
      100 * b^2 * (∑ i, (occ m i : ℝ)) ≤ 10 * b * quad A r m v := by
    unfold quad
    rw [Finset.mul_sum, Finset.mul_sum (a := (r : ℝ)),
        Finset.mul_sum (a := 100 * b^2), Finset.mul_sum (a := 10 * b),
        ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi : (occ m i : ℝ) ≤ r := by exact_mod_cast hm i
    change 10 * r * b * z i ^ 2 - r * z i ^ 4 - 100 * b^2 * occ m i ≤
      10 * b * ((r - 2 * (occ m i : ℝ)) * z i ^ 2)
    linear_combination
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (occ m i)) (sq_nonneg ((z i)^2 - 10 * b)) +
      mul_nonneg (sub_nonneg.mpr hi) (pow_nonneg (sq_nonneg (z i)) 2)
  have hc : 100 * (∑ i, (occ m i : ℝ)) ≤ card I * (r : ℝ) := by
    rw [← Nat.cast_sum, sum_occ]
    exact_mod_cast hD
  have h2 : (∑ i, z i^2) = card I * b := hA.second v
  have h4 : (∑ i, z i^4) ≤ 3 * card I * b^2 := hA.fourth v
  rw [h2] at hsum
  apply pos_of_mul_pos_right _ (show 0 ≤ 10 * b by positivity)
  have hx : 0 < 6 * (card I : ℝ) * r * b^2 := by positivity
  linear_combination hsum + (r : ℝ) * h4 + b^2 * hc + hx

end ABCHeight.Mixed.Row
