import ABCHeight.Interpolation.LowMoment

/-!
# Power-sum charts with missing coordinates

The chart consists of independent coordinates on the high slots and a
degree drop on the low slots after clearing a common Frobenius power N.
Only the implication from nonvanishing on the chart to nonvanishing
on the marked sums is required.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

structure Chart (marks : Set K) (r k p N : ℕ) (F : ℕ → MP K) (c : ℕ → K) : Prop where
  positive : 1 ≤ N
  admissible : ∀ i < r-k, c i ∈ marks
  independent : ∀ i, k ≤ i → i < r → F i = X i ^ N
  compressed : ∀ i < k, ∀ e ∈ (F i).support, p * ordinary e ≤ N
  separates : ∀ P : MP K, Uses r P → aeval F P ≠ 0 → aeval (powSums (r-k) c) P ≠ 0

def chartTerm (P : MP K) (F : ℕ → MP K) (v e : Exp) : K :=
  (aeval F (monomial e (P.coeff e))).coeff v

lemma chart_moment {P : MP K} {r k : ℕ} (hkr : k ≤ r) (hs : Uses r P)
    (F : ℕ → MP K) (v b : Exp) (hb : b.support ⊆ range k) :
    (aeval F (hasse b P * monomial b 1)).coeff v =
       ∑ e ∈ P.support, (factor k e b : K) * chartTerm P F v e := by
  conv_lhs => pattern P; rw [P.as_sum]
  unfold hasse
  rw [map_sum, coeff_sum, sum_mul, map_sum, coeff_sum]
  refine sum_congr rfl fun e he => ?_
  change (aeval F (hasse b (monomial e (P.coeff e)) * monomial b 1)).coeff v = _
  rw [scaled_term (hs e he) hb hkr, map_mul, aeval_C]
  exact coeff_C_mul _ _ _

lemma chart_survives {P : MP K} {r k : ℕ} (hkr : k ≤ r) (hs : Uses r P)
    (F : ℕ → MP K) (v : Exp)
    (h0 : ∑ e ∈ P.support with low k e = 0, chartTerm P F v e ≠ 0) :
    ∃ b : Exp, b.support ⊆ range k ∧
      (∃ e ∈ P.support, low k e = b ∧ chartTerm P F v e ≠ 0) ∧
      aeval F (hasse b P) ≠ 0 := by
  obtain ⟨b,hb,hsurv,hM⟩ := moment_survives _ _ h0
  refine ⟨b,hb,hsurv,fun h => hM ?_⟩
  rw [← chart_moment hkr hs _ _ _ hb, map_mul, h, zero_mul]
  rfl

namespace Chart

variable {marks : Set K} {r k p N : ℕ} {F : ℕ → MP K} {c : ℕ → K}

lemma pure (h : Chart marks r k p N F c) {e : Exp}
    (hs : e.support ⊆ range r) (he : low k e = 0) (a : K) :
    aeval F (monomial e a) = monomial (N • e) a := by
  rw [aeval_monomial]
  conv_rhs => rw [monomial_eq, Finsupp.prod_of_support_subset (N • e)
    (show (N • e).support ⊆ e.support from Finsupp.support_smul)
    (fun i n => (X i : MP K) ^ n) (by simp)]
  change C a * _ = _
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have hi' : k ≤ i := le_of_not_gt fun hlt =>
    Finsupp.mem_support_iff.mp hi (low_eq_zero.mp he i hlt)
  change F i ^ e i = _
  rw [h.independent _ hi' (mem_range.mp (hs hi)), ← pow_mul, Finsupp.smul_apply, smul_eq_mul]

lemma pure_nonzero (h : Chart marks r k p N F c) {P : MP K} (hs : Uses r P)
    {a : Exp} (ha : a ∈ P.support) (hl : low k a = 0) :
    ∑ e ∈ P.support with low k e = 0, chartTerm P F (N • a) e ≠ 0 := by
  rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨ha,hl⟩)]
  · unfold chartTerm
    rw [h.pure (hs a ha) hl, coeff_monomial, ite_eq_left rfl]
    exact mem_support_iff.mp ha
  intro e he hne
  obtain ⟨hes,hel⟩ := mem_filter.mp he
  unfold chartTerm
  rw [h.pure (hs e hes) hel, coeff_monomial]
  refine ite_eq_right fun heq => hne ?_
  ext i
  have heq' := DFunLike.congr_fun heq i
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at heq'
  exact Nat.eq_of_mul_eq_mul_left h.positive heq'

end Chart
end ABCHeight.Interpolation
