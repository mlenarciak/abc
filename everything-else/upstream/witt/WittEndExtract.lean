import WittArcCore
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Ring

/-!
# Coefficient extraction under a uniform polynomial degree bound
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {m D : ℕ}

/-- The function is represented by a polynomial of degree at most m. -/
def Small (m : ℕ) (g : k → k) : Prop :=
  ∃ P : Polynomial k, P.natDegree ≤ m ∧ ∀ x, P.eval x = g x

/-- If the t-polynomials P(x,t) have degree at most D and every section
at fixed t has x-degree at most m, then the t^D coefficient has the
same x-degree bound. No polynomial hypothesis in the pair is needed. -/
theorem small_top [Infinite k] (P : k → Polynomial k)
    (hdeg : ∀ x, (P x).natDegree ≤ D)
    (h : ∀ t : k, Small m (fun x => (P x).eval t)) :
    Small m (fun x => (P x).coeff D) := by
  classical
  obtain ⟨s,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set k).Infinite).exists_subset_card_eq (D+1)
  unfold Small at h
  choose Q hQ he using h
  let c (t : k) := (∏ u ∈ s.erase t, (t-u))⁻¹
  refine ⟨∑ t ∈ s, C (c t) * Q t, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_C_mul_le _ _).trans (hQ t)
  intro x
  have hd : (P x).degree < (s.card : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [hs]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (hdeg x))
  have hi : Set.InjOn (fun t : k => t) s := Set.injOn_id _
  have H := Lagrange.coeff_eq_sum hi hd
  rw [hs,Nat.add_sub_cancel] at H
  dsimp only
  rw [H, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro t _
  rw [eval_mul, eval_C, he, div_eq_mul_inv, mul_comm]

/-- Isolate the maximal indices before evaluating the remaining sum.
Each summand can have its own degree bound. -/
theorem small_top_sum [Infinite k] {ι : Type*} (s : Finset ι) (d : ι → ℕ)
    (P : ι → k → Polynomial k)
    (hD : ∀ i ∈ s, d i ≤ D)
    (hdeg : ∀ i ∈ s, ∀ x, (P i x).natDegree ≤ d i)
    (h : ∀ t : k, Small m (fun x => ∑ i ∈ s, (P i x).eval t)) :
    Small m (fun x => ∑ i ∈ s with d i = D, (P i x).coeff (d i)) := by
  have hs : Small m (fun x => (∑ i ∈ s, P i x).coeff D) := by
    apply small_top (fun x => ∑ i ∈ s, P i x)
    · intro x
      exact natDegree_sum_le_of_forall_le s _ (fun i hi => (hdeg i hi x).trans (hD _ hi))
    · intro t
      simpa only [eval_finsetSum] using h t
  convert hs using 1
  funext x
  rw [finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split
  · next he => rw [he]
  · next he =>
    exact (coeff_eq_zero_of_natDegree_lt
      ((hdeg i hi x).trans_lt (lt_of_le_of_ne (hD i hi) he))).symm

end ABCHeight.WittArc
