module
public import MixedOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Factorial.Basic

/-! A factorial measure on row-capped exponent vectors. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row
open Finset
variable {I C : Type} [Fintype I] [Fintype C]

def mass (r : ℕ) (m : Mon (I × C)) : ℝ :=
  (∏ i, (Nat.factorial (r - occ m i) : ℝ)) /
  (∏ x, (Nat.factorial (m x) : ℝ))

theorem mass_pos (r : ℕ) (m : Mon (I × C)) : 0 < mass r m :=
  div_pos (prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _)
    (prod_pos fun _ _ => by exact_mod_cast Nat.factorial_pos _)

private theorem local_product {A : Type} [Fintype A] (f g : A → ℝ) (i : A) (c : ℝ)
    (he : ∀ j, j ≠ i → f j = g j) (hc : f i = c * g i) : ∏ j, f j = c * ∏ j, g j := by
  classical
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ g (mem_univ i), hc, mul_assoc]
  have hs : ∏ j ∈ univ.erase i, f j = ∏ j ∈ univ.erase i, g j :=
    prod_congr rfl fun j hj => he _ (mem_erase.mp hj).1
  rw [hs]

theorem mass_shift {r : ℕ} (x : I × C) (m : Mon (I × C))
    (hm : occ m x.1 < r) :
    mass r (m + slot x) * ((m x : ℝ) + 1) * (r - (occ m x.1 : ℝ)) = mass r m := by
  classical
  have hn := local_product (fun i => (Nat.factorial (r - occ m i) : ℝ))
    (fun i => (Nat.factorial (r - occ (m + slot x) i) : ℝ)) x.1
    (r - (occ m x.1 : ℝ))
    (by intro j hj; rw [occ_add, occ_slot, ite_eq_right (Ne.symm hj), add_zero])
    (by
      rw [occ_add, occ_slot, ite_eq_left rfl,
        show r - occ m x.1 = r - (occ m x.1 + 1) + 1 by omega, Nat.factorial_succ]
      have h : ((r - (occ m x.1 + 1) + 1 : ℕ) : ℝ) = r - (occ m x.1 : ℝ) := by
        rw [show r - (occ m x.1 + 1) + 1 = r - occ m x.1 by omega, Nat.cast_sub hm.le]
      rw [Nat.cast_mul, h])
  have hd := local_product (fun y => (Nat.factorial ((m + slot x) y) : ℝ))
    (fun y => (Nat.factorial (m y) : ℝ)) x (m x + 1 : ℝ)
    (by intro y hy; simp [slot,hy])
    (by simp [slot, Nat.factorial_succ])
  unfold mass
  rw [hn, hd]
  have hc : (m x : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_comm ((m x : ℝ) + 1), ← div_div, div_mul_cancel₀ _ hc]
  ring

theorem shift_sum (r : ℕ) (x : I × C) (f : Mon (I × C) → Mon (I × C) → ℝ) :
    ∑ m ∈ (box I C r).filter (fun m => occ m x.1 < r), f m (m + slot x) =
    ∑ m ∈ (box I C r).filter (fun m => slot x ≤ m), f (m - slot x) m := by
  refine sum_bij' (fun m _ => m + slot x) (fun m _ => m - slot x) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_filter, mem_box, safe_add]
    rw [mem_filter, mem_box] at hm
    exact ⟨hm, le_add_self⟩
  · intro m hm
    rw [mem_filter, mem_box] at hm ⊢
    rw [← safe_add, tsub_add_cancel_of_le hm.2]
    exact hm.1
  · intro m _
    exact add_tsub_cancel_right _ _
  · intro m hm
    exact tsub_add_cancel_of_le (mem_filter.mp hm).2
  · intro m _
    rw [add_tsub_cancel_right]

omit [Fintype I] [Fintype C] in
theorem off_eq {x : I × C} {m : Mon (I × C)} (h : ¬ slot x ≤ m) : m x = 0 := by
  change ¬Finsupp.single x 1 ≤ m at h
  rw [Finsupp.single_le_iff] at h
  omega

end ABCHeight.Mixed.Row
