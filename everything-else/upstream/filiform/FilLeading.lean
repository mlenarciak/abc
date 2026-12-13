module

public import FilShear
public import OAI.NumberTheory.ABC.Transport.BoxWord

/-!
The commutator with B(x) raises the leading position by one and
multiplies its coefficient by x. This is the building block for
both bulk words and congruence repairs.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real Finset
open scoped Pointwise

variable {s n : ℕ} {u v : Vec s} {x y : ℤ}

def Low (n : ℕ) (v : Vec s) : Prop := ∀ i, i.val < n → v i = 0

structure Lead (n : ℕ) (x : ℤ) (v : Vec s) : Prop where
  low : Low n v
  val : ∀ i, i.val = n → v i = x

theorem Lead.add (h : Lead n x u) (k : Lead n y v) : Lead n (x+y) (u+v) := by
  constructor
  · intro i hi
    rw [Pi.add_apply, h.low i hi, k.low i hi, add_zero]
  · intro i hi
    rw [Pi.add_apply, h.val i hi, k.val i hi]

theorem Lead.sub (h : Lead n x u) (k : Lead n x v) : Low (n+1) (u-v) := by
  intro i hi
  rw [Pi.sub_apply, sub_eq_zero]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
  · rw [h.val i he, k.val i he]
  · rw [h.low i hl, k.low i hl]

theorem Low.done (h : Low s v) : v = 0 := by
  funext i
  exact h i i.isLt

theorem Lead.first [NeZero s] : Lead 0 x (spike (0:Fin s) x) := by
  constructor
  · intro i hi
    omega
  · intro i hi
    rw [spike, ite_eq_left (Fin.ext hi.symm)]

theorem Lead.bend (h : Lead n x v) (z : ℤ) :
    Lead (n+1) (z*x) (Filiform.bend z v) := by
  rw [bend_sum]
  constructor
  · intro i hi
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [Pi.smul_apply, descend_apply]
    split
    · rw [h.low _ (by simp only; omega), smul_zero]
    · exact smul_zero _
  · intro i hi
    rw [Finset.sum_apply, Finset.sum_eq_single 0]
    · rw [Pi.smul_apply, Ring.choose_one_right, descend_apply, ite_eq_left (by omega),
        h.val _ (by simp only; omega), zsmul_eq_mul, Int.cast_id]
    · intro j _ hj
      rw [Pi.smul_apply, descend_apply]
      split
      · rw [h.low _ (by simp only; omega), smul_zero]
      · exact smul_zero _
    · simp [show 0 < s by omega]

theorem vector_neg (v : Vec s) : vector (-v) = (vector v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← vector_add, neg_add_cancel, vector_zero]

theorem B_neg (s : ℕ) (x : ℤ) : B s (-x) = (B s x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← B_add, neg_add_cancel]
  rfl

theorem A_neg (s : ℕ) [NeZero s] (x : ℤ) : A s (-x) = (A s x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← A_add, neg_add_cancel, A, spike_zero, vector_zero]

theorem vector_move (v : Vec s) (x : ℤ) :
    B s x * vector v = vector (shift x v) * B s x := by
  apply Mask.ext <;> simp [B,vector]

theorem vector_bend (v : Vec s) (x : ℤ) :
    vector (bend x v) = B s x * vector v * (B s x)⁻¹ * (vector v)⁻¹ := by
  rw [vector_move, mul_inv_cancel_right, bend, sub_eq_add_neg, vector_add, vector_neg]

end ABCHeight.Filiform
