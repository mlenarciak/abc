import LabelPrices
import ABCHeight.Descent.Stage

/-!
# Realizing the ordered charges by mixtures of actual labels

The labels belong to the coefficient field. Only their distinctness
and the identity of the label at the origin are required here.
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

variable {F : Type*} [Field F] {N k : ℕ} {v : Profile} {τ t : ℝ}

/-- The list may be part of a larger set of marked places. -/
structure Labels (v : Profile) (k N : ℕ) (τ : ℝ) (s : Finset F) (D : F → ℝ)
    (ℓ : ℕ → F) : Prop where
  scale : 0 < τ
  size : 4 ≤ N
  zero : ℓ 0 = 0
  inside : ∀ i < N, ℓ i ∈ s
  inj : ∀ i < N, ∀ j < N, ℓ i = ℓ j → i = j
  cost : ∀ i < N, D (ℓ i) = τ * price v k i

variable {s : Finset F} {D : F → ℝ} {ℓ : ℕ → F}

theorem Labels.origin (h : Labels v k N τ s D ℓ) :
    0 ∈ s ∧ D 0 = τ * (v.twiceOrigin/2) := by
  have hn := h.size
  constructor
  · rw [← h.zero]
    exact h.inside _ (by omega)
  rw [← h.zero, h.cost _ (by omega), price_first]

def onField [DecidableEq F] (ℓ : ℕ → F) (t : ℝ) (N : ℕ) (x : F) : ℝ :=
  ∑ i ∈ range N, if ℓ i = x then prob t i else 0

theorem Labels.prob_on [DecidableEq F] (h : Labels v k N τ s D ℓ)
    (t : ℝ) (i : ℕ) (hi : i < N) : onField ℓ t N (ℓ i) = prob t i := by
  unfold onField
  rw [sum_eq_single_of_mem i (mem_range.mpr hi), ite_eq_left rfl]
  intro j hj ne
  exact ite_eq_right (fun he => ne (h.inj j (mem_range.mp hj) i hi he))

theorem Labels.field_sum [DecidableEq F] (h : Labels v k N τ s D ℓ)
    (t : ℝ) (f : F → ℝ) :
    (∑ x ∈ s, onField ℓ t N x * f x) = ∑ i ∈ range N, prob t i * f (ℓ i) := by
  unfold onField
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem (ℓ i) (h.inside i (mem_range.mp hi)), ite_eq_left rfl]
  intro j _ hj
  rw [ite_eq_right (Ne.symm hj), zero_mul]

theorem Labels.early (h : Labels v k N τ s D ℓ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hn : 1 ≤ N*t) :
    LabelMixture s D t (τ*(v.twiceOrigin/2 + reduced v k t)) 1 := by
  classical
  have hs := h.size
  have h0 : onField ℓ t N 0 = t := by
    conv_lhs => rhs; rw [← h.zero]
    rw [h.prob_on t 0 (by omega), prob_first hu]
  have hw (x : F) (_ : x ∈ s) :
      0 ≤ onField ℓ t N x ∧ onField ℓ t N x ≤ onField ℓ t N 0 := by
    rw [h0]
    by_cases he : ∃ i < N, ℓ i = x
    · obtain ⟨i, hi, rfl⟩ := he
      rw [h.prob_on t i hi]
      exact prob_interval ht i
    have hz : onField ℓ t N x = 0 := by
      exact sum_eq_zero (fun i hi => ite_eq_right (fun hh => he ⟨i, mem_range.mp hi, hh⟩))
    rw [hz]
    exact ⟨le_rfl, ht⟩
  have hm : ∑ x ∈ s, onField ℓ t N x = 1 := by
    simpa only [mul_one, prob_total ht hn] using h.field_sum t (fun _ => 1)
  have he : (∑ x ∈ s, onField ℓ t N x * D x) = τ*(v.twiceOrigin/2 + reduced v k t) := by
    rw [h.field_sum, ← prob_price v k ht hn, mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h.cost i (mem_range.mp hi)]
    ring
  have ans : LabelMixture s D (onField ℓ t N 0)
      (∑ x ∈ s, onField ℓ t N x * D x) 1 := LabelMixture.labels _ hw hm
  rwa [h0, he] at ans

end ABCHeight.Descent.Check
