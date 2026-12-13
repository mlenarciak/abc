module

public import FilColumns

/-!
Repeated differences of the first column vector yield an integral
triangular basis with diagonal 0!, 1!, …, (s−1)!.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open OAI.NumberTheory.ABC.Decoder

variable {s : ℕ}

def delta (s : ℕ) : Vec s →+ Vec s := act 1 - AddMonoidHom.id _

theorem delta_apply (v : Vec s) (i : Fin s) :
    delta s v i = ∑ k : (row i).Mid,
       entry (D s 1) ((row i).left k) * v (rowOf ((row i).right k)) := by
  change entry (D s 1 * column v) (row i) - v i = _
  rw [entry_mul, D_last _ _ rfl, column_row, zero_add, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [entry_column, Root.right_j, row_last, ite_eq_left rfl]

theorem mid_lt (i : Fin s) (k : (row i).Mid) :
    (rowOf ((row i).right k)).val < i.val := by
  have h := k.property
  simp only [Fin.lt_def, row_first, row_last] at h
  rw [rowOf_val, Root.right_i]
  omega

theorem delta_vanish {n : ℕ} (v : Vec s) (h : ∀ i : Fin s, i.val < n → v i = 0)
    (i : Fin s) (hi : i.val < n+1) : delta s v i = 0 := by
  rw [delta_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [h _ (lt_of_lt_of_le (mid_lt i k) (Nat.le_of_lt_succ hi)), mul_zero]

theorem delta_lead {n : ℕ} (v : Vec s) (h : ∀ i : Fin s, i.val < n → v i = 0)
    (hn : n+1 < s) :
    delta s v ⟨n+1,hn⟩ = ((n:ℤ)+1)*v ⟨n,by omega⟩ := by
  let i : Fin s := ⟨n+1,hn⟩
  let k : (row i).Mid := ⟨⟨s-1-n, by omega⟩, by
    change s-1-(n+1) < s-1-n ∧ s-1-n < s
    omega⟩
  have hk : k.val.val = s-1-n := rfl
  have he : rowOf ((row i).right k) = ⟨n,by omega⟩ := by
    apply Fin.ext
    rw [rowOf_val, Root.right_i, hk]
    simp only
    omega
  have ha : ((row i).left k).step = 1 := by
    change s-1-n-(s-1-(n+1))=1
    omega
  have hb : (rowOf ((row i).left k)).val = n+1 := by
    rw [rowOf_val, Root.left_i, row_first]
    change s-1-(s-1-(n+1))=n+1
    omega
  change delta s v i = _
  rw [delta_apply, Finset.sum_eq_single k]
  · rw [he, D_row, ha, hb, Nat.choose_one_right, one_pow, one_mul, Nat.cast_add, Nat.cast_one]
  · intro j _ hj
    have hh := mid_lt i j
    have hh' : j.val.val ≠ k.val.val := fun e => hj (Subtype.ext (Fin.ext e))
    have hj' : (rowOf ((row i).right j)).val < n := by
      change s-1-j.val.val < n+1 at hh
      change s-1-j.val.val < n
      have := j.property.2
      rw [hk] at hh'
      omega
    rw [h _ hj', mul_zero]
  · simp

variable [NeZero s]

def basis (s : ℕ) [NeZero s] : ℕ → Vec s
  | 0 => spike 0 1
  | n+1 => delta s (basis s n)

theorem basis_zero (s : ℕ) [NeZero s] : basis s 0 = spike 0 1 := rfl
theorem basis_succ (n : ℕ) : basis s (n+1) = delta s (basis s n) := rfl

theorem basis_vanish (n : ℕ) (i : Fin s) (hi : i.val < n) :
    basis s n i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih => exact delta_vanish (basis s n) ih _ hi

theorem basis_lead (n : ℕ) (hn : n < s) :
    basis s n ⟨n,hn⟩ = (n.factorial:ℤ) := by
  induction n with
  | zero => simp [basis_zero, spike]
  | succ n ih =>
    rw [basis_succ, delta_lead _ (basis_vanish n), ih, Nat.factorial_succ]
    push_cast
    rfl

@[simp] theorem basis_nil : basis s s = 0 := by
  funext i
  exact basis_vanish _ _ i.isLt

theorem basis_top : basis s (s-1) = spike (top s) ((s-1).factorial : ℤ) := by
  funext i
  rw [spike]
  split
  · rename_i h
    rw [← h]
    exact basis_lead _ _
  · rename_i h
    exact basis_vanish _ _ (by have : s-1 ≠ i.val := fun e => h (Fin.ext e); omega)

end ABCHeight.Filiform
