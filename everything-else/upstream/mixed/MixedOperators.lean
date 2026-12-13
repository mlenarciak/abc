module
public import MixedRow
public import Mathlib.Tactic.Ring

/-! Local lowering and raising operators and their exact commutator. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row

open MvPolynomial
variable {I C R : Type} [CommRing R]

def down (x : I × C) : Vec (I × C) R →ₗ[R] Vec (I × C) R where
  toFun v m := v (m + slot x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem down_apply (x : I × C) (v : Vec (I × C) R) (m : Mon (I × C)) :
    down x v m = v (m + slot x) := rfl

variable [Fintype C]

def up (r : ℕ) (x : I × C) : Vec (I × C) R →ₗ[R] Vec (I × C) R where
  toFun v m := (m x : R) * ((r : R) - occ m x.1 + 1) * v (m - slot x)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' a v := by
    funext d
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]

theorem up_apply (r : ℕ) (x : I × C) (v : Vec (I × C) R) (m : Mon (I × C)) :
    up r x v m = (m x : R) * ((r : R) - occ m x.1 + 1) * v (m - slot x) := rfl

theorem of_up_ne {r : ℕ} {x : I × C} {v : Vec (I × C) R} {m : Mon (I × C)}
    (hne : up r x v m ≠ 0) : slot x ≤ m := by
  apply Finsupp.single_le_iff.mpr
  by_contra! h
  have hm : m x = 0 := by omega
  exact hne (by simp [up_apply, hm])

theorem up_shift (r : ℕ) (x : I × C) (v : Vec (I × C) R) (m : Mon (I × C)) :
    up r x v (m + slot x) =
      ((m x : R) + 1) * ((r : R) - occ m x.1) * v m := by
  classical
  rw [up_apply, add_tsub_cancel_right, occ_add, occ_slot, ite_eq_left rfl,
      Finsupp.add_apply, Finsupp.single_eq_same]
  push_cast
  ring

theorem commute [DecidableEq I] [DecidableEq C] (r : ℕ)
    (x y : I × C) (v : Vec (I × C) R) (m : Mon (I × C)) :
    down x (up r y v) m - up r y (down x v) m =
      (if x = y then ((r : R) - occ m x.1) * v m else 0) -
      if x.1 = y.1 then (m y : R) * v (m + slot x - slot y) else 0 := by
  rw [down_apply, up_apply _ _ _ m, down_apply]
  by_cases h : x = y
  · subst y
    rw [up_shift, ite_eq_left rfl, ite_eq_left rfl, add_tsub_cancel_right]
    by_cases hz : m x = 0
    · simp [hz]
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz))]
    ring
  · rw [up_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h),
        add_zero, occ_add, occ_slot, ite_eq_right h]
    by_cases hz : m y = 0
    · simp [hz]
    rw [show m - slot y + slot x = m + slot x - slot y from
      Finsupp.sub_single_one_add hz]
    by_cases hxy : x.1 = y.1
    · rw [ite_eq_left hxy, ite_eq_left hxy]
      push_cast
      ring
    · rw [ite_eq_right hxy, ite_eq_right hxy, add_zero]
      ring

end ABCHeight.Mixed.Row
