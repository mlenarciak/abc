module

public import FilGroup
public import ThinRecover
public import Mathlib.Algebra.Group.Hom.End

/-!
The Pascal action on the last column, using reversed row order.
The action is additive, and acts by conjugation in UT.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra

variable {s : ℕ}

def row (j : Fin s) : Root s := ⟨⟨s-1-j.val, by omega⟩, Fin.last _, by
  change s-1-j.val < s
  omega⟩

def rowOf (r : Root s) : Fin s := ⟨s-1-r.i.val, by have := r.lt; omega⟩

@[simp] theorem rowOf_row (j : Fin s) : rowOf (row j) = j := by
  apply Fin.ext
  change s-1-(s-1-j.val)=j.val
  omega

@[simp] theorem row_last (j : Fin s) : (row j).j.val = s := rfl
@[simp] theorem row_first (j : Fin s) : (row j).i.val = s-1-j.val := rfl
@[simp] theorem rowOf_val (r : Root s) : (rowOf r).val = s-1-r.i.val := rfl

theorem row_rowOf (r : Root s) (h : r.j.val = s) : row (rowOf r) = r := by
  apply Root.ext <;> apply Fin.ext
  · have := r.lt
    rw [row_first,rowOf_val]
    omega
  · exact h.symm

def column (v : Vec s) : G s ℤ :=
  G.ofEntry fun r => if r.j.val = s then v (rowOf r) else 0

theorem entry_column (v : Vec s) (r : Root s) :
    entry (column v) r = if r.j.val = s then v (rowOf r) else 0 := entry_ofEntry _ _

@[simp] theorem column_row (v : Vec s) (j : Fin s) :
    entry (column v) (row j) = v j := by
  rw [entry_column, row_last, ite_eq_left rfl, rowOf_row]

theorem column_injective : Function.Injective (column (s:=s)) := by
  intro v w h
  funext j
  rw [← column_row v j, ← column_row w j, h]

theorem entry_column_mul (v : Vec s) (g : G s ℤ) (r : Root s) :
    entry (column v * g) r = entry (column v) r + entry g r := by
  rw [entry_mul]
  have hz (k : r.Mid) : entry (column v) (r.left k) = 0 := by
    have := k.property.2
    rw [entry_column, Root.left_j, ite_eq_right (by omega)]
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]

theorem column_add (v w : Vec s) : column (v+w) = column v * column w := by
  apply entry_ext
  intro r
  rw [entry_column_mul, entry_column, entry_column, entry_column]
  split <;> simp

@[simp] theorem column_zero : column (0 : Vec s) = 1 := by
  apply entry_ext
  intro r
  simp [entry_column]

def D (s : ℕ) (z : ℤ) := axis (pascal s) z

theorem D_add (z t : ℤ) : D s (z+t) = D s z * D s t := horizontal_pascal _ _ _

@[simp] theorem D_zero : D s 0 = 1 := Unitriangular.scale_zero _

theorem D_last (z : ℤ) (r : Root s) (h : r.j.val = s) :
    entry (D s z) r = 0 := by
  unfold D entry
  rw [pascal_apply _ r.lt.le, Nat.choose_eq_zero_of_lt (by have := r.lt; omega),
    Nat.cast_zero, mul_zero]

theorem D_row (z : ℤ) (r : Root s) : entry (D s z) r =
    z ^ r.step * (Nat.choose (rowOf r).val r.step : ℤ) :=
  pascal_apply _ r.lt.le

def raw (z : ℤ) (v : Vec s) : Vec s := fun i => entry (D s z * column v) (row i)

theorem D_column_raw (z : ℤ) (v : Vec s) :
    D s z * column v = column (raw z v) * D s z := by
  apply entry_ext
  intro r
  rw [entry_column_mul, entry_column]
  split
  · rename_i h
    rw [D_last _ _ h, add_zero, raw, row_rowOf _ h]
  · rename_i h
    have hz (k : r.Mid) : entry (column v) (r.right k) = 0 := by
      rw [entry_column, Root.right_j, ite_eq_right h]
    rw [entry_mul, entry_column, ite_eq_right h]
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

def act (z : ℤ) : Vec s →+ Vec s where
  toFun := raw z
  map_zero' := by
    apply column_injective
    apply mul_right_cancel (b:=D s z)
    rw [← D_column_raw, column_zero, mul_one, one_mul]
  map_add' v w := by
    apply column_injective
    apply mul_right_cancel (b:=D s z)
    rw [← D_column_raw, column_add, ← mul_assoc, D_column_raw, mul_assoc,
        D_column_raw, column_add, mul_assoc]

theorem D_column (z : ℤ) (v : Vec s) :
    D s z * column v = column (act z v) * D s z := D_column_raw _ _

@[simp] theorem act_zero (v : Vec s) : act 0 v = v := by
  have he := D_column 0 v
  rw [D_zero, one_mul, mul_one] at he
  exact column_injective he.symm

theorem act_add (z t : ℤ) (v : Vec s) : act (z+t) v = act z (act t v) := by
  apply column_injective
  apply mul_right_cancel (b:=D s (z+t))
  rw [← D_column, D_add, mul_assoc, D_column, ← mul_assoc, D_column, mul_assoc]

end ABCHeight.Filiform
