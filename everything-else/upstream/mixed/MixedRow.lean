module
public import MixedDigits

/-! The monomial down-set for the common row cap. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row

open Fintype
variable {I C : Type} [Fintype C]
abbrev slot (x : I × C) := Finsupp.single x 1

def occ (m : Mon (I × C)) (i : I) := ∑ h, m (i,h)
def safe (r : ℕ) (m : Mon (I × C)) := ∀ i, occ m i ≤ r

@[simp] theorem occ_zero (i : I) : occ (0 : Mon (I × C)) i = 0 := by
  simp [occ]

@[simp] theorem occ_add (m n : Mon (I × C)) (i : I) : occ (m+n) i = occ m i + occ n i := by
  simp [occ, Finset.sum_add_distrib]

@[simp] theorem occ_slot [DecidableEq I] (x : I × C) (i : I) :
    occ (slot x) i = if x.1 = i then 1 else 0 := by
  classical
  rcases x with ⟨j,h⟩
  by_cases hj : j = i
  · subst i
    simp [occ, slot, Finsupp.single_apply]
  · simp [occ, slot, hj]

theorem occ_ge (m : Mon (I × C)) (x : I × C) : m x ≤ occ m x.1 :=
  Finset.single_le_sum (f := fun h => m (x.1,h)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x.2)

theorem lower (r : ℕ) : Lower (safe (I := I) (C := C) r) := by
  intro m n h i
  have := h i
  rw [occ_add] at this
  omega

theorem safe_add {r : ℕ} (m : Mon (I × C)) (x : I × C) :
    safe r (m + slot x) ↔ safe r m ∧ occ m x.1 < r := by
  classical
  constructor
  · intro hm
    have := hm x.1
    rw [occ_add, occ_slot, ite_eq_left rfl] at this
    exact ⟨lower r m _ hm, this⟩
  · rintro ⟨hm,hx⟩ i
    rw [occ_add, occ_slot]
    by_cases h : x.1 = i
    · subst i
      rw [ite_eq_left rfl]
      exact hx
    · simpa only [ite_eq_right h, add_zero] using hm i

theorem high_safe [Fintype I] {r : ℕ} {t : I × C → ℕ} :
    Lower (fun m => safe r (high t m)) := by
  intro m n h i
  refine le_trans (Finset.sum_le_sum ?_) (h i)
  intro k _
  rw [high_apply, high_apply, Finsupp.add_apply]
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

variable [Fintype I]

theorem sum_occ (m : Mon (I × C)) : ∑ i, occ m i = wt (fun _ => 1) m := by
  simp [occ, wt_sum, Fintype.sum_prod_type]

theorem wt_le {r : ℕ} {m : Mon (I × C)} (hm : safe r m) :
    wt (fun _ => 1) m ≤ card I * r := by
  rw [← sum_occ]
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hm i)

def box (I C : Type) [Fintype I] [Fintype C] (r : ℕ) : Finset (Mon (I × C)) :=
  (show {m : Mon (I × C) | safe r m}.Finite from
    (Finsupp.finite_of_nat_weight_le (fun _ => 1) (fun _ => one_ne_zero) (card I * r)).subset
      (fun _ hm => wt_le hm)).toFinset

@[simp] theorem mem_box {r : ℕ} {m : Mon (I × C)} : m ∈ box I C r ↔ safe r m :=
  Set.Finite.mem_toFinset _

end ABCHeight.Mixed.Row
