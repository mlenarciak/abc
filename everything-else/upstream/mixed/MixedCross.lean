module
public import MixedForm
public import Mathlib.Tactic.Linarith

/-! The off-diagonal row shifts cost at most one copy of the occupancy. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Mixed.Row
open Finset
variable {I C : Type} [Fintype I] [Fintype C]
local notation "V" => Vec (I × C) ℝ

def corner (r : ℕ) (x y : I × C) : V →ₗ[ℝ] V :=
  (down x).comp (up r y) - (up r y).comp (down x)

def diag (r : ℕ) (i : I) (v : V) : ℝ :=
  ∑ m ∈ box I C r, mass r m * (r - (occ m i : ℝ)) * (v m)^2

def cross (r : ℕ) (i : I) (h k : C) (v w : V) : ℝ :=
  ∑ m ∈ box I C r, mass r m * m (i,k) * (v m * w (m + slot (i,h) - slot (i,k)))

def fee (r : ℕ) (x : I × C) (v : V) : ℝ :=
  ∑ m ∈ box I C r, mass r m * m x * (v m)^2

theorem cross_bound (r : ℕ) (i : I) (h k : C) (v w : V) :
    2 * cross r i h k v w ≤ fee r (i,k) v + fee r (i,h) w := by
  unfold cross fee
  rw [← exchange r i h k (fun m => (w m)^2), Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  have hnn : 0 ≤ mass r m * (m (i,k) : ℝ) :=
    mul_nonneg (mass_pos _ _).le (Nat.cast_nonneg _)
  linarith only [mul_nonneg hnn (sq_nonneg (v m - w (m + slot (i,h) - slot (i,k))))]

omit [Fintype I] in
theorem corner_zero (r : ℕ) {x y : I × C} (h : x.1 ≠ y.1) (v : V) :
    corner r x y v = 0 := by
  classical
  funext m
  have hn : x ≠ y := fun he => h (congrArg Prod.fst he)
  change down x (up r y v) m - up r y (down x v) m = 0
  rw [commute, ite_eq_right h, ite_eq_right hn, sub_zero]

theorem corner_br [DecidableEq C] (r : ℕ) (i : I) (h k : C) (v : C → V) :
    bracket r (v h) (corner r (i,h) (i,k) (v k)) =
      (if h = k then diag r i (v h) else 0) - cross r i h k (v h) (v k) := by
  classical
  unfold bracket diag cross
  have hh (f : Mon (I × C) → ℝ) :
      (if h = k then ∑ m ∈ box I C r, f m else 0) =
      ∑ m ∈ box I C r, if h = k then f m else 0 := by
    by_cases hz : h = k <;> simp [hz]
  rw [hh, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [show corner r (i,h) (i,k) (v k) m = _ from commute r (i,h) (i,k) (v k) m]
  by_cases he : h = k <;> simp [he] <;> ring

private theorem all_fee (r : ℕ) (i : I) (v : C → V) :
    ∑ h, ∑ k, fee r (i,k) (v h) =
    ∑ h, ∑ m ∈ box I C r, mass r m * occ m i * (v h m)^2 := by
  refine sum_congr rfl fun h _ => ?_
  unfold fee
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [occ, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]

theorem corner_lower (r : ℕ) (i : I) (v : C → V) :
    ∑ h, ∑ m ∈ box I C r, mass r m * (r - 2 * (occ m i : ℝ)) * (v h m)^2 ≤
    ∑ h, ∑ k, bracket r (v h) (corner r (i,h) (i,k) (v k)) := by
  classical
  have hc : ∑ h, ∑ k, cross r i h k (v h) (v k) ≤ ∑ h, ∑ k, fee r (i,k) (v h) := by
    have hh := sum_le_sum (s := univ) (fun h _ => sum_le_sum (s := univ)
      (fun k _ => cross_bound r i h k (v h) (v k)))
    simp only [← Finset.mul_sum, sum_add_distrib] at hh
    rw [sum_comm (f := fun h k => fee r (i,h) (v k))] at hh
    linarith only [hh]
  rw [all_fee] at hc
  simp only [corner_br, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  refine le_trans ?_ (sub_le_sub_left hc _)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  unfold diag
  rw [← sum_sub_distrib]
  refine sum_le_sum fun m _ => le_of_eq ?_
  ring

end ABCHeight.Mixed.Row
