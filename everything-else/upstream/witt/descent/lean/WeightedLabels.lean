import PrefixBounds
import Mathlib.Algebra.Polynomial.Roots

/-!
# Multiplicities at distinct scalar labels

At the zero label a diagonal increment has the sharper cost.
The estimates apply in arbitrary characteristic.
-/

open Finset Polynomial

namespace ABCHeight.Descent

variable {F : Type*} [Field F]

theorem multiplicity_budget (P : F[X]) (s : Finset F) :
    ∑ c ∈ s, rootMultiplicity c P ≤ P.natDegree := by
  classical
  calc
    _ = ∑ c ∈ s, P.roots.count c := by simp only [count_roots]
    _ ≤ ∑ c ∈ s ∪ P.roots.toFinset, P.roots.count c :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => Nat.zero_le _)
    _ = P.roots.card := Multiset.sum_count_eq_card
      (fun a ha => mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

theorem weighted_multiplicity (P : F[X]) (s : Finset F) (w : F → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hw : ∀ c ∈ s, w c ≤ p) :
    ∑ c ∈ s, w c * (rootMultiplicity c P : ℝ) ≤ p * P.natDegree := by
  calc
    _ ≤ ∑ c ∈ s, p * (rootMultiplicity c P : ℝ) :=
      sum_le_sum (fun c hc => mul_le_mul_of_nonneg_right (hw c hc) (by positivity))
    _ ≤ _ := by
      rw [← mul_sum, ← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast multiplicity_budget P s) hp

/-- Apply the order estimates to one nonzero scalar coefficient.
`R` is the exponent of the base variable and `j` that of the increment.
The amount `S` has already been used by earlier diagonal factors. -/
theorem weighted_diagonal [DecidableEq F] (P : F[X]) (s : Finset F)
    (w D : F → ℝ) {r p S R j μ : ℝ}
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hz : 0 ∈ s) (h0 : w 0 = p)
    (hw : ∀ c ∈ s, 0 ≤ w c ∧ w c ≤ p) (hm : ∑ c ∈ s, w c = 1)
    (hdeg : (P.natDegree : ℝ) ≤ μ)
    (h : ∀ c ∈ s, R ≤ D c - S + (r-1)*j + r * rootMultiplicity c P -
      (if c = 0 then r*j else 0)) :
    R ≤ (∑ c ∈ s, w c * D c) - S + (r*(1-p)-1)*j + r*p*μ := by
  have hi (c : F) (hc : c ∈ s) :
      w c * R ≤ w c * D c - w c * S + w c * ((r-1)*j) +
        r * (w c * rootMultiplicity c P) - (if c = 0 then w c * (r*j) else 0) := by
    refine (mul_le_mul_of_nonneg_left (h c hc) (hw c hc).1).trans ?_
    split <;> apply le_of_eq <;> ring
  have ha := sum_le_sum hi
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, sum_ite_eq',
    hz, ↓reduceIte, hm, h0] at ha
  have ht := weighted_multiplicity P s w hp (fun c hc => (hw c hc).2)
  linarith only [ha, mul_le_mul_of_nonneg_left ht hr,
    mul_le_mul_of_nonneg_left hdeg (mul_nonneg hr hp)]

end ABCHeight.Descent
