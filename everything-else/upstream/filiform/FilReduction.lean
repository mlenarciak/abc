module

public import FilEstimates
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
Coordinate reduction commutes with the group law once the replacement
prime is larger than the nilpotence step. The representatives are chosen
before the shift is evaluated.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform

variable {s ℓ : ℕ}

def red (s ℓ : ℕ) (g : Mask s) (i : Dim s) : ZMod (ℓ^s) :=
  ((entry g i : ℤ) : ZMod (ℓ^s))

def reduce (ℓ : ℕ) (g : Mask s) : Mask s :=
  ⟨fun i => g.col i % (ℓ^s : ℕ), g.z % (ℓ^s : ℕ)⟩

theorem entry_reduce (g : Mask s) (i : Dim s) :
    entry (reduce ℓ g) i = entry g i % (ℓ^s : ℕ) := by cases i <;> rfl

@[simp] theorem red_reduce (ℓ : ℕ) (g : Mask s) : red s ℓ (reduce ℓ g) = red s ℓ g := by
  funext i
  rw [red,red,entry_reduce,ZMod.intCast_mod]

theorem choose_congr {x y : ℤ} (h : (x : ZMod (ℓ^s)) = y)
    (hp : ℓ.Prime) {j : ℕ} (hj : j < ℓ) :
    ((Ring.choose x j : ℤ) : ZMod (ℓ^s)) = ((Ring.choose y j : ℤ) : ZMod (ℓ^s)) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hu := (Nat.coprime_of_lt_prime (Nat.succ_ne_zero n) hj hp).pow_left s
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply hu.isCoprime.dvd_of_dvd_mul_left
    rw [Nat.cast_succ, mul_sub, choose_recur, choose_recur,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_mul, h, ih (by omega), sub_self]

theorem shift_congr {x y : ℤ} {u v : Vec s}
    (h : (x : ZMod (ℓ^s)) = y) (hv : ∀ i, (u i : ZMod (ℓ^s)) = v i)
    (hp : ℓ.Prime) (hs : s ≤ ℓ) (i : Fin s) :
    (shift x u i : ZMod (ℓ^s)) = (shift y v i : ZMod (ℓ^s)) := by
  simp only [shift, Finset.sum_apply, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have he := choose_congr h hp (lt_of_lt_of_le (Finset.mem_range.mp hj) hs)
  rw [Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul,
    Int.cast_id, Int.cast_id, Int.cast_mul, Int.cast_mul, he, descend_apply, descend_apply]
  split
  · rw [hv]
  · rfl

theorem red_mul (hp : ℓ.Prime) (hs : s ≤ ℓ) {g g' h h' : Mask s}
    (hg : red s ℓ g = red s ℓ g') (hh : red s ℓ h = red s ℓ h') :
    red s ℓ (g*h) = red s ℓ (g'*h') := by
  have hz : (g.z : ZMod (ℓ^s)) = g'.z := congrFun hg none
  funext i
  cases i with
  | none =>
    have ht : (h.z : ZMod (ℓ^s)) = h'.z := congrFun hh none
    simp only [red,entry,z_mul,Int.cast_add,hz,ht]
  | some i =>
    have ht : (g.col i : ZMod (ℓ^s)) = g'.col i := congrFun hg (some i)
    simp only [red,entry,col_mul,Pi.add_apply,Int.cast_add,ht]
    rw [shift_congr hz (fun j => (show (h.col j : ZMod (ℓ^s)) = h'.col j from
      congrFun hh (some j))) hp hs]

theorem red_pair {x y : Mask s} (hp : ℓ.Prime) (hs : s ≤ ℓ)
    (h : red s ℓ x = red s ℓ y) (i : Dim s) :
    (ℓ:ℤ)^s ∣ entry (x⁻¹*y) i := by
  have he := red_mul hp hs (g:=x⁻¹) rfl h.symm
  rw [inv_mul_cancel] at he
  have hi : ((entry (x⁻¹*y) i : ℤ) : ZMod (ℓ^s)) = 0 := by
    refine (congrFun he i).trans ?_
    cases i <;> simp [red, entry]
  rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow] at hi

variable [NeZero s]

theorem red_center {x y : ℤ} (h : (x : ZMod (ℓ^s)) = y) :
    red s ℓ (center s x) = red s ℓ (center s y) := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    simp only [red,entry,center,vector,spike]
    split <;> simp [h]

theorem red_simple {x y : ℤ} (i : Fin s) (h : (x : ZMod (ℓ^s)) = y) :
    red s ℓ (simple i x) = red s ℓ (simple i y) := by
  funext j
  unfold simple
  split
  · cases j with
    | none => rfl
    | some j =>
      simp only [red,entry,A,vector,spike]
      split <;> simp [h]
  · cases j with
    | none => exact h
    | some j => rfl

end ABCHeight.Filiform
