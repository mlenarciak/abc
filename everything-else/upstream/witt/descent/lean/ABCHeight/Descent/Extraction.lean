import ABCHeight.Descent.Profile
import Extraction

/-!
# Leading prefixes and low-slot derivatives on the same polynomial class

No restrictions on the characteristic or on the real cutoff are needed.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Finset

lemma split_weights {e : ℕ →₀ ℕ} {r : ℕ}
    (hs : ∀ i ∈ e.support, 2+i ≤ r) (h : ℝ) :
    wt (lower h e) = removed h (exponent e) r ∧
    ((upper h e).degree:ℝ) = remainingDeg h (exponent e) r := by
  cases r with
  | zero =>
    have hz : e = 0 := by
      ext i
      exact Finsupp.notMem_support_iff.mp (fun hi => by have := hs i hi; omega)
    have hl : lower h e = 0 := by ext; simp [hz,lower,Finsupp.filter_apply]
    have hu : upper h e = 0 := by ext; simp [hz,upper,Finsupp.filter_apply]
    simp [hl,hu,wt,removed,remainingDeg]
  | succ r =>
    have bound (p : ℕ → Prop) [DecidablePred p] :
        (e.filter p).support ⊆ range r := by
      rw [Finsupp.support_filter]
      intro i hi
      have := hs i (mem_filter.mp hi).1
      exact mem_range.mpr (by omega)
    have hl : (lower h e).support ⊆ range r := bound _
    have hu : (upper h e).support ⊆ range r := bound _
    constructor
    · rw [wt,Finsupp.weight_apply,Finsupp.sum_of_support_subset _ hl
          (fun i n => n • ((2+i:ℕ):ℝ)) (by simp),
        removed,sum_range_succ']
      simp only [exponent,mul_zero,ite_self,add_zero]
      apply sum_congr rfl
      intro i _
      have he : ((2+i:ℕ):ℝ) = ((i+1:ℕ):ℝ)+1 := by push_cast; ring
      rw [nsmul_eq_mul,lower,Finsupp.filter_apply,he]
      split <;> simp [mul_comm]
    · have hq : (upper h e).degree = (upper h e).sum fun _ n => n := rfl
      rw [hq,Finsupp.sum_of_support_subset _ hu (fun _ n => n) (by simp),
          remainingDeg,sum_range_succ',Nat.cast_sum]
      simp only [exponent,ite_self,add_zero]
      apply sum_congr rfl
      intro i _
      have he : ((2+i:ℕ):ℝ) = ((i+1:ℕ):ℝ)+1 := by push_cast; ring
      rw [upper,Finsupp.filter_apply,he]
      split <;> simp_all only [not_not,Nat.cast_zero,↓reduceIte]

variable {F : Type*} [Field F] {s : Finset F} {D : F → ℝ} {r : ℕ}
    {L : ℝ} {P : ZP ℕ F}

theorem Admissible.extraction (ha : Admissible s D r L P) (hz : 0 ∈ s) (h : ℝ) :
    ∃ (W α : ℕ → ℝ) (L' : ℝ) (P' : ZP ℕ F),
      W 0 = 0 ∧ W r ≤ L ∧
      (∀ i < r, W (i+1) - W i = ((i:ℝ)+1)*α i) ∧
      (∀ i < r, W i ≤ 0 ∨ ∃ l Q, Admissible s D i l Q ∧ W i ≤ l) ∧
      Admissible s D r L' P' ∧ L ≤ L' + removed h α r ∧
      (mass P':ℝ) ≤ D 0 / 4 + remainingDeg h α r := by
  obtain ⟨e,he⟩ := leading_exists ha.nonzero
  have hw := (ha.ordinary_slice hz he.mem).1
  obtain ⟨hl,hu⟩ := split_weights (ha.support_bound he.mem) h
  obtain ⟨hd,hm⟩ := ha.derivative hz he.mem h
  refine ⟨cumulative e,exponent e,_,_,cumulative_start e,?_,fun i _ => cumulative_step e i,
    ?_,hd,?_,?_⟩
  · rwa [ha.full_weight he.mem]
  · intro i _
    right
    refine ⟨_,_,ha.prefix he i,?_⟩
    rw [cumulative,le_sub_iff_add_le,← wt_add,lower_upper]
    exact hw
  · rw [hl,sub_add_cancel]
  rwa [← hu]

end ABCHeight.Descent.Tangent
