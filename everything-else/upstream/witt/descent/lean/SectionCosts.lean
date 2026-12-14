import InitialOrders

/-!
# From two-step and energy inequalities to section data

The normalization is unchanged. The table for the prior bounds is
rounded upwards using integer division.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent.Check

variable {v : Profile} {d : ℕ → ℝ} {n i : ℕ}

theorem even_cost (x : ℕ) : val (x*unit/2) = (x:ℝ)/2 := by
  rw [show unit = 5000000*2 by rfl, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  norm_num [val, unit]
  ring

theorem prior_cost (h : Initial v d n) (i : ℕ) :
    (i:ℝ)*(d 0 + d 1) ≤ val (up (unit*i*v.twiceOrigin*v.p) (v.p-1)) := by
  have hp := h.prime_lb
  refine le_trans ?_ (val_up _ (by omega : 0 < v.p-1))
  rw [Nat.cast_sub (by omega : 1 ≤ v.p), Nat.cast_one, val,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left h.pair (Nat.cast_nonneg i)).trans ?_
  have hunit : (unit:ℝ) ≠ 0 := by norm_num [unit]
  apply le_of_eq
  rw [mul_div_assoc', show (unit:ℝ)*i*v.twiceOrigin*v.p =
    i*((v.twiceOrigin:ℝ)*v.p)*unit by ring, mul_div_cancel_right₀ _ hunit]

theorem Initial.prior (h : Initial v d n) (hi : i ≤ n) : d (i+1) ≤ U v i := by
  unfold U Check.prior
  dsimp only
  rw [val_add]
  let j := (i+1)/2
  have hj : j = (i+1)/2 := rfl
  rcases Nat.mod_two_eq_zero_or_one (i+1) with hm | hm
  · rw [hm, ite_eq_left rfl, even_cost, Nat.add_zero, ← hj]
    have he := (h.alternating j).1 (by omega)
    rw [show 2*j = i+1 by omega] at he
    exact he.trans (add_le_add h.base (prior_cost h j))
  rw [hm, ite_eq_right (by decide : (1:ℕ) ≠ 0), ← hj]
  have ho := (h.alternating j).2 (by omega)
  rw [show 2*j+1 = i+1 by omega] at ho
  have hh : val 0 = 0 := by simp [val]
  rw [hh, zero_add]
  refine le_trans ?_ (prior_cost h (j+1))
  rw [Nat.cast_succ]
  linarith only [ho, h.first]

theorem mean_update (d : ℕ → ℝ) (hi : 2 ≤ i) :
    mean d (i+1) = mean d i + (d (i+1) - mean d i) / ((i:ℝ)+1) := by
  have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  unfold mean
  rw [sum_range_succ _ (i+1), Nat.cast_succ]
  field_simp
  ring

end ABCHeight.Descent.Check
