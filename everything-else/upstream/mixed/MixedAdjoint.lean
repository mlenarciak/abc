module
public import MixedMass

/-! Adjointness and the symmetry of the off-diagonal row shifts. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row
open Finset
variable {I C : Type} [Fintype I] [Fintype C]

def scopedVec (r : ℕ) {R : Type} [Zero R] (v : Vec (I × C) R) : Prop :=
  ∀ m, v m ≠ 0 → safe r m

def bracket (r : ℕ) (v w : Vec (I × C) ℝ) :=
  ∑ m ∈ box I C r, mass r m * v m * w m

theorem adjoint {r : ℕ} (x : I × C) (v w : Vec (I × C) ℝ) (hv : scopedVec r v) :
    bracket r (down x v) w = bracket r v (up r x w) := by
  let f (m n : Mon (I × C)) := mass r m * v n * w m
  refine Eq.trans ?_ ((shift_sum r x f).trans ?_)
  · unfold bracket
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro m hm hn
    have hh : v (m + slot x) = 0 := by
      by_contra ht
      exact hn (mem_filter.mpr ⟨hm, ((safe_add m x).mp (hv _ ht)).2⟩)
    rw [down_apply,hh,mul_zero,zero_mul]
  · unfold bracket
    refine Eq.trans ?_ (sum_subset (filter_subset (fun m => slot x ≤ m) (box I C r)) ?_)
    · refine sum_congr rfl fun m hm => ?_
      obtain ⟨hm', hle⟩ := mem_filter.mp hm
      obtain ⟨a,ha⟩ := exists_add_of_le hle
      rw [add_comm] at ha
      subst m
      have h := ((safe_add a x).mp (mem_box.mp hm')).2
      unfold f
      rw [add_tsub_cancel_right, up_shift, ← mass_shift x a h]
      ring
    · intro m hm hn
      have he : ¬ slot x ≤ m := fun hh => hn (mem_filter.mpr ⟨hm, hh⟩)
      simp [up_apply, off_eq he]

private theorem transport (r : ℕ) (x : I × C) (f : Mon (I × C) → ℝ) :
    ∑ m ∈ box I C r, mass r m * m x * f (m - slot x) =
    ∑ m ∈ (box I C r).filter (fun m => occ m x.1 < r),
      mass r m / ((r : ℝ) - occ m x.1) * f m := by
  refine Eq.trans ?_ (shift_sum r x
    (fun m _ => mass r m / ((r : ℝ) - occ m x.1) * f m)).symm
  refine Eq.trans (sum_subset (filter_subset (fun m => slot x ≤ m) (box I C r)) ?_).symm ?_
  · intro m hm hn
    have he : ¬ slot x ≤ m := fun hh => hn (mem_filter.mpr ⟨hm, hh⟩)
    simp [off_eq he]
  · refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm', hle⟩ := mem_filter.mp hm
    obtain ⟨a,ha⟩ := exists_add_of_le hle
    rw [add_comm] at ha
    subst m
    have h := ((safe_add a x).mp (mem_box.mp hm')).2
    rw [add_tsub_cancel_right, Finsupp.add_apply, Finsupp.single_eq_same,
      Nat.cast_add, Nat.cast_one, ← mass_shift x a h, mul_div_cancel_right₀]
    exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast h))

theorem exchange (r : ℕ) (i : I) (h k : C) (f : Mon (I × C) → ℝ) :
    ∑ m ∈ box I C r, mass r m * m (i,k) * f (m + slot (i,h) - slot (i,k)) =
    ∑ m ∈ box I C r, mass r m * m (i,h) * f m := by
  let g (m : Mon (I × C)) := f (m + slot (i,h))
  refine Eq.trans ?_ ((transport r (i,k) g).trans ((transport r (i,h) g).symm.trans ?_))
  · refine sum_congr rfl fun m _ => ?_
    by_cases hz : m (i,k) = 0
    · simp [hz]
    unfold g
    rw [Finsupp.sub_single_one_add hz]
  · refine sum_congr rfl fun m _ => ?_
    by_cases hz : m (i,h) = 0
    · simp [hz]
    unfold g
    rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz))]

end ABCHeight.Mixed.Row
