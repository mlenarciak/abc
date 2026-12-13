module

/- Shared labels indexed by subsets of the parties. An extra anchor party
   belongs to every shared label. Each bipartition is identified by its
   nonempty shore opposite that anchor. -/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Basic.Real.Basic

open Finset

namespace ABCHeight.CutPrice

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Opposite shores of the anchor. -/
public abbrev Cut (α : Type*) := {s : Finset α // s.Nonempty}

/-- A shared label on S and the anchor crosses this cut exactly
when S intersects the opposite shore. -/
@[expose] public def crosses (S : Finset α) (B : Cut α) : ℝ :=
  if Disjoint S B.val then 0 else 1

omit [Fintype α] in
private theorem signed_empty (s : Finset α) :
    ∑ S ∈ s.powerset, (-1 : ℝ)^S.card = if s = ∅ then 1 else 0 := by
  have h := prod_one_add (f := fun _ : α => (-1:ℝ)) s
  simp only [add_neg_cancel, prod_const] at h
  rw [← h]
  split
  · subst s; simp
  · exact zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ‹s ≠ ∅›))

/-- The integer incidence inverse using the supersets of the complement
of the given shore A. Thus each coordinate can be isolated with no
denominator in tensor-product ratios. -/
public theorem incidence (A B : Cut α) :
    ∑ S ∈ A.val.powerset, (-1:ℝ)^(S.card+1)*crosses (A.valᶜ ∪ S) B =
      if A = B then 1 else 0 := by
  have total : ∑ S ∈ A.val.powerset, (-1:ℝ)^S.card = 0 := by
    rw [signed_empty,ite_eq_right A.property.ne_empty]
  have hdis (S : Finset α) :
      Disjoint (A.valᶜ ∪ S) B.val ↔ B.val ⊆ A.val ∧ Disjoint S B.val := by
    rw [disjoint_union_left]
    have hc : Disjoint A.valᶜ B.val ↔ B.val ⊆ A.val := by
      rw [disjoint_left]
      constructor
      · intro h x hx
        by_contra ng
        exact h (mem_compl.mpr ng) hx
      · intro h x hx hx'
        exact mem_compl.mp hx (h hx')
    exact and_congr_left' hc
  by_cases BA : B.val ⊆ A.val
  · have eq (S : Finset α) :
        (-1:ℝ)^(S.card+1)*crosses (A.valᶜ ∪ S) B =
        (if Disjoint S B.val then (-1:ℝ)^S.card else 0) - (-1:ℝ)^S.card := by
      by_cases ds : Disjoint S B.val <;> simp [crosses,hdis,BA,ds,pow_succ]
    have hfil : A.val.powerset.filter (fun S => Disjoint S B.val) =
        (A.val \ B.val).powerset := by
      ext S
      simp only [mem_filter,mem_powerset]
      rw [disjoint_left]
      constructor
      · rintro ⟨le,ds⟩ x hx
        exact mem_sdiff.mpr ⟨le hx,ds hx⟩
      · intro h
        exact ⟨fun _ hx => (mem_sdiff.mp (h hx)).1,
          fun _ hx => (mem_sdiff.mp (h hx)).2⟩
    simp only [eq,sum_sub_distrib,total,sub_zero,← sum_filter,hfil,signed_empty]
    have hab : A.val \ B.val = ∅ ↔ A = B := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subtype.ext (Subset.antisymm h BA), by rintro rfl; exact Subset.rfl⟩
    simp [hab]
  · have ne : A ≠ B := by rintro rfl; exact BA Subset.rfl
    simp [crosses,hdis,BA,pow_succ,sum_neg_distrib,total,ne]

#print axioms incidence

end ABCHeight.CutPrice
