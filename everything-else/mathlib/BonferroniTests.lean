import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Algebra.Order.Group.Int

open Finset

#print axioms Finset.sum_powerset_card_le_neg_one_pow
#print axioms Finset.sum_powerset_card_le_indicator
#print axioms Finset.inclusion_exclusion_sum_biUnion_remainder
#print axioms Finset.inclusion_exclusion_sum_biUnion
#print axioms Finset.bonferroni_sum_biUnion
#print axioms Finset.bonferroni_card_biUnion

-- Several indices may stand for the same set. A point of multiplicity 3
-- contributes 1, -2, 1, 0 to the error at degrees 0, 1, 2, 3 respectively.
example (k : ℕ) :
    (1 : ℤ) - (∑ t : (range 3).powerset.filter (·.Nonempty) with #t.val ≤ k,
      (-1 : ℤ) ^ (#t.val + 1) * #(t.val.inf' (mem_filter.1 t.property).2
        (fun _ ↦ ({0} : Finset ℕ)))) = (-1 : ℤ) ^ k * (Nat.choose 2 k) := by
  have he : (range 3).biUnion (fun _ ↦ ({0} : Finset ℕ)) = {0} := by
    ext x
    simp [show ∃ i : ℕ, i < 3 from ⟨0, by decide⟩]
  simpa [he] using inclusion_exclusion_sum_biUnion_remainder
    (range 3) (fun _ ↦ ({0} : Finset ℕ)) (1 : ℕ → ℤ) k

example (k : ℕ) (S : ℕ → Finset ℕ) (f : ℕ → ℤ) :
    ∑ t : (∅ : Finset ℕ).powerset.filter (·.Nonempty) with #t.val ≤ k,
      (-1 : ℤ) ^ (#t.val + 1) • ∑ a ∈ t.val.inf' (mem_filter.1 t.property).2 S, f a = 0 := by
  simpa using inclusion_exclusion_sum_biUnion_remainder ∅ S f k
