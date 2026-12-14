import LabelMass
import KnotCosts

/-!
# Pricing the labels

After the origin the next three entries have surcharge `2*g`. Each
subsequent group of three raises the surcharge by `jump`.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

def price (v : Profile) (k i : ℕ) :=
  (v.twiceOrigin:ℝ)/2 + 2*v.g*atLeast 1 i +
    v.jump * ∑ j ∈ range k, atLeast (3*(j+1)+1) i

variable {N : ℕ} {t : ℝ}

theorem price_first (v : Profile) (k : ℕ) :
    price v k 0 = (v.twiceOrigin:ℝ)/2 := by
  have he (j : ℕ) : atLeast (3*(j+1)+1) 0 = 0 := by
    exact ite_eq_right (by omega)
  simp only [price, he, sum_const_zero, mul_zero, add_zero]
  norm_num [atLeast]

theorem prob_steps (k : ℕ) (ht : 0 ≤ t) (hn : 1 ≤ N*t) :
    (∑ i ∈ range N, prob t i * ∑ j ∈ range k, atLeast (3*(j+1)+1) i) =
      tailCost t k := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [prob_tail ht hn, rest]
  push_cast
  rfl

theorem prob_price (v : Profile) (k : ℕ) (ht : 0 ≤ t) (hn : 1 ≤ N*t) :
    (∑ i ∈ range N, prob t i * price v k i) =
      v.twiceOrigin/2 + reduced v k t := by
  unfold price
  simp only [mul_add (prob t _), sum_add_distrib, ← sum_mul]
  simp_rw [mul_left_comm _ (2*(v.g:ℝ)) (atLeast 1 _),
    mul_left_comm _ (v.jump:ℝ) (∑ j ∈ range k, atLeast (3*(j+1)+1) _)]
  rw [← mul_sum, ← mul_sum, prob_total ht hn, prob_tail ht hn, prob_steps k ht hn]
  rw [rest, Nat.cast_one, one_mul, one_mul, reduced]
  ring

theorem node_at (v : Profile) (k : ℕ) (t : ℝ) :
    charge v (k+1) * part (node (k+1)-t) =
      v.jump*part (1-(3*((k:ℝ)+1)+1)*t) := by
  rw [charge, ite_eq_right (Nat.succ_ne_zero _), node, Nat.cast_succ, mul_assoc,
    ← part_mul (by positivity)]
  have he : (3*((k:ℝ)+1)+1) * (1/(3*((k:ℝ)+1)+1)-t) =
      1-(3*((k:ℝ)+1)+1)*t := by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity)]
  rw [he]

theorem reduced_eq (v : Profile) (k : ℕ) (t : ℝ) :
    polygon (range (k+1)) (charge v) node t = reduced v k t := by
  unfold polygon
  rw [sum_range_succ']
  simp_rw [node_at]
  unfold reduced tailCost
  rw [← mul_sum]
  have h0 : node 0 = 1 := by norm_num [node]
  rw [h0, charge, ite_eq_left rfl, add_comm]

end ABCHeight.Descent.Check
