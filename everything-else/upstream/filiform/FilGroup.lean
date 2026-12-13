module

public import FilShift
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
The integral mask group. The two letters are the horizontal lines of
the orbit, and an arbitrary vector in the last position is central.
-/

@[expose] public section
namespace ABCHeight.Filiform

variable {s : ℕ}

@[ext] structure Mask (s : ℕ) where
  col : Vec s
  z : ℤ
  deriving DecidableEq

instance : Mul (Mask s) where
  mul x y := ⟨x.col + shift x.z y.col, x.z + y.z⟩

instance : One (Mask s) := ⟨⟨0,0⟩⟩

instance : Inv (Mask s) where
  inv x := ⟨-(shift (-x.z) x.col), -x.z⟩

@[simp] theorem col_mul (x y : Mask s) : (x * y).col = x.col + shift x.z y.col := rfl
@[simp] theorem z_mul (x y : Mask s) : (x * y).z = x.z + y.z := rfl
@[simp] theorem col_one : (1 : Mask s).col = 0 := rfl
@[simp] theorem z_one : (1 : Mask s).z = 0 := rfl
@[simp] theorem col_inv (x : Mask s) : x⁻¹.col = -(shift (-x.z) x.col) := rfl
@[simp] theorem z_inv (x : Mask s) : x⁻¹.z = -x.z := rfl

instance : Group (Mask s) where
  mul_assoc x y z := by apply Mask.ext <;> simp only [col_mul, z_mul,
    shift_add, shift_add_vec, add_assoc]
  one_mul x := by apply Mask.ext <;> simp
  mul_one x := by apply Mask.ext <;> simp
  inv_mul_cancel x := by apply Mask.ext <;> simp

/-- An elementary axis in the abelian part of the mask. -/
def spike (i : Fin s) (x : ℤ) : Vec s := fun j => if i = j then x else 0

def vector (v : Vec s) : Mask s := ⟨v,0⟩

def A (s : ℕ) [NeZero s] (x : ℤ) : Mask s := vector (spike 0 x)

def B (s : ℕ) (x : ℤ) : Mask s := ⟨0,x⟩

def top (s : ℕ) [NeZero s] : Fin s := ⟨s-1, by have := NeZero.pos s; omega⟩

def center (s : ℕ) [NeZero s] (x : ℤ) : Mask s := vector (spike (top s) x)

def simple [NeZero s] (i : Fin s) (x : ℤ) :=
  if i = 0 then A s x else B s x

@[simp] theorem vector_zero : vector (0 : Vec s) = 1 := rfl

@[simp] theorem spike_zero (i : Fin s) : spike i 0 = 0 := by ext; simp [spike]

theorem vector_add (v w : Vec s) : vector (v+w) = vector v * vector w := by
  apply Mask.ext
  · rw [col_mul]
    change v+w = v + shift 0 w
    rw [shift_zero]
  · simp [vector]

theorem spike_add (i : Fin s) (x y : ℤ) : spike i (x+y) = spike i x + spike i y := by
  ext j
  simp only [spike, Pi.add_apply]
  split <;> simp

theorem A_add [NeZero s] (x y : ℤ) : A s (x+y) = A s x * A s y := by
  rw [A, spike_add, vector_add]
  rfl

theorem B_add (x y : ℤ) : B s (x+y) = B s x * B s y := by
  apply Mask.ext
  · rw [col_mul]
    change 0 = 0 + shift x (0 : Vec s)
    simp
  · rfl

@[simp] theorem simple_zero [NeZero s] (i : Fin s) : simple i 0 = 1 := by
  unfold simple
  split
  · simp [A]
  · rfl

theorem simple_add [NeZero s] (i : Fin s) (x y : ℤ) :
    simple i (x+y) = simple i x * simple i y := by
  unfold simple
  split
  · exact A_add _ _
  · exact B_add _ _

theorem center_add [NeZero s] (x y : ℤ) :
    center s (x+y) = center s x * center s y := by
  rw [center, spike_add, vector_add]
  rfl

@[simp] theorem down_end [NeZero s] (y : ℤ) : down s (spike (top s) y) = 0 := by
  funext i
  rw [down_apply]
  split
  · rfl
  · rename_i hi
    have hh : top s ≠ (⟨i.val-1,by omega⟩ : Fin s) := by
      intro he
      have e : s-1 = i.val-1 := congrArg Fin.val he
      omega
    rw [spike, ite_eq_right hh]
    rfl

@[simp] theorem shift_end [NeZero s] (z y : ℤ) :
    shift z (spike (top s) y) = spike (top s) y := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih => rw [shift_succ, ih, down_end, add_zero]
  | pred n ih =>
    apply next_injective
    change shift _ _ + _ = _ + _
    rw [← shift_succ, sub_add_cancel, ih, down_end, add_zero]

theorem center_comm [NeZero s] (y : ℤ) (g : Mask s) :
    center s y * g = g * center s y := by
  apply Mask.ext <;> simp [center,vector,add_comm]

end ABCHeight.Filiform
