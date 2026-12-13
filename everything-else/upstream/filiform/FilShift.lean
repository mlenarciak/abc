module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.Abel

/-!
The integral shift v ↦ (1+X)^z v modulo X^s. We first prove the
one-step recurrence and deduce the action law in both directions.
-/

@[expose] public section
namespace ABCHeight.Filiform
open Finset

abbrev Vec (s : ℕ) := Fin s → ℤ

variable {s : ℕ}

/-- Multiplication by X modulo X^s. -/
def down (s : ℕ) : Vec s →+ Vec s where
  toFun v i := if i.val = 0 then 0 else v ⟨i.val-1, by omega⟩
  map_zero' := by ext i; simp
  map_add' v w := by ext i; simp; split <;> simp

@[simp] theorem down_apply (v : Vec s) (i : Fin s) :
    down s v i = if i.val = 0 then 0 else v ⟨i.val-1, by omega⟩ := rfl

def descend : ℕ → Vec s →+ Vec s
  | 0 => .id _
  | j+1 => (down _).comp (descend j)

@[simp] theorem descend_zero (v : Vec s) : descend 0 v = v := rfl
@[simp] theorem descend_succ (j : ℕ) (v : Vec s) :
    descend (j+1) v = down s (descend j v) := rfl

theorem descend_apply (n : ℕ) (v : Vec s) (i : Fin s) :
    descend n v i = if n ≤ i.val then v ⟨i.val-n,by omega⟩ else 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [descend_succ, down_apply]
    split
    · rw [ite_eq_right (by omega)]
    · rw [ih]
      split_ifs with h h'
      · congr 1
        exact Fin.ext (by simp only; omega)
      · change n ≤ i.val-1 at h; omega
      · change ¬ n ≤ i.val-1 at h; omega
      · rfl

@[simp] theorem descend_last (v : Vec s) : descend s v = 0 := by
  funext i
  rw [descend_apply, ite_eq_right (not_le_of_gt i.isLt)]
  rfl

/-- z-th shift, using generalized binomial coefficients. -/
def shift (z : ℤ) (v : Vec s) : Vec s :=
  ∑ j ∈ range s, (Ring.choose z j) • descend j v

@[simp] theorem shift_add_vec (z : ℤ) (v w : Vec s) :
    shift z (v+w) = shift z v + shift z w := by
  simp only [shift, map_add, smul_add, Finset.sum_add_distrib]

@[simp] theorem shift_zero_vec (z : ℤ) : shift z (0 : Vec s) = 0 := by simp [shift]

@[simp] theorem shift_neg_vec (z : ℤ) (v : Vec s) : shift z (-v) = -shift z v := by
  simp only [shift, map_neg, smul_neg, Finset.sum_neg_distrib]

@[simp] theorem shift_zero (v : Vec s) : shift 0 v = v := by
  rcases s with _ | s
  · exact Subsingleton.elim _ _
  rw [shift, sum_range_succ']
  simp [Ring.choose_zero_succ]

theorem shift_succ (z : ℤ) (v : Vec s) :
    shift (z+1) v = shift z v + down s (shift z v) := by
  have he : ∑ j ∈ range s, Ring.choose z j • descend (j+1) v =
      down s (shift z v) := by simp only [shift, map_sum, map_zsmul, descend_succ]
  have hc : ∑ j ∈ range s, Ring.choose z (j+1) • descend (j+1) v + v = shift z v := by
    calc
      _ = ∑ j ∈ range (s+1), Ring.choose z j • descend j v := by
        rw [sum_range_succ', Ring.choose_zero_right, one_smul, descend_zero]
      _ = shift z v := by rw [sum_range_succ, descend_last, smul_zero, add_zero]; rfl
  calc
    _ = ∑ j ∈ range (s+1), Ring.choose (z+1) j • descend j v := by
      rw [sum_range_succ, descend_last, smul_zero, add_zero]; rfl
    _ = _ := by
      rw [sum_range_succ', Ring.choose_zero_right, one_smul, descend_zero]
      simp only [Ring.choose_succ_succ, add_smul, sum_add_distrib]
      rw [add_assoc, hc, he, add_comm]

theorem next_injective : Function.Injective (fun v : Vec s => v + down s v) := by
  intro v w h
  have he (n : ℕ) (hn : n < s) : v ⟨n,hn⟩ = w ⟨n,hn⟩ := by
    induction n with
    | zero => simpa only [Pi.add_apply, down_apply, ite_true, add_zero] using congrFun h ⟨0,hn⟩
    | succ n ih =>
      have hh := congrFun h ⟨n+1,hn⟩
      simp only [Pi.add_apply, down_apply, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
        ih (by omega), add_left_inj] at hh
      exact hh
  funext i
  exact he i.val i.isLt

theorem shift_add (z t : ℤ) (v : Vec s) :
    shift (z+t) v = shift z (shift t v) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_right_comm, shift_succ, ih, shift_succ]
  | pred n ih =>
    apply next_injective
    change shift _ _ + _ = shift _ _ + _
    rw [← shift_succ, ← shift_succ, add_right_comm, sub_add_cancel, ih]

end ABCHeight.Filiform
