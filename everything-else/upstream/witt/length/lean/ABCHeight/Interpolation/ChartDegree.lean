import ABCHeight.Interpolation.ExtractChart

/-!
# Cost of a surviving low coefficient

Fix a pure high term of ordinary degree a and a global upper bound
m on ordinary degree. A nonzero marked evaluation can be recovered
at low ordinary order at most p(m-a)/(p-1).
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical Pointwise

variable {K : Type*} [CommRing K]

private lemma mul_degree {P Q : MP K} {p a b : ℕ}
    (hP : ∀ d ∈ P.support, p*ordinary d ≤ a)
    (hQ : ∀ d ∈ Q.support, p*ordinary d ≤ b) :
    ∀ d ∈ (P*Q).support, p*ordinary d ≤ a+b := by
  intro d hd
  obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp (support_mul P Q hd)
  rw [map_add, mul_add]
  exact Nat.add_le_add (hP e he) (hQ f hf)

private lemma prod_degree {ι : Type*} (s : Finset ι) (G : ι → MP K) {p : ℕ} (a : ι → ℕ)
    (h : ∀ i ∈ s, ∀ d ∈ (G i).support, p*ordinary d ≤ a i) :
    ∀ d ∈ (∏ i ∈ s, G i).support, p*ordinary d ≤ ∑ i ∈ s, a i := by
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    rw [prod_empty, mem_support_iff, coeff_one] at hd
    split at hd
    · rename_i h
      simp [← h]
    · contradiction
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact mul_degree (h _ (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma pow_degree {P : MP K} {p a : ℕ}
    (h : ∀ d ∈ P.support, p*ordinary d ≤ a) (n : ℕ) :
    ∀ d ∈ (P^n).support, p*ordinary d ≤ n*a := by
  simpa only [prod_const, sum_const, card_range, smul_eq_mul] using
    prod_degree (range n) (fun _ => P) (fun _ => a) (fun _ _ => h)

lemma ordinary_sum (e : Exp) : ordinary e = ∑ i ∈ e.support, e i := by
  simp [ordinary, Finsupp.weight_apply, Finsupp.sum]

namespace Chart

variable {marks : Set K} {r k p N : ℕ} {F : ℕ → MP K} {c : ℕ → K}

lemma degree (h : Chart marks r k p N F c) {P : MP K} {a e : Exp}
    (hs : e.support ⊆ range r) (ht : chartTerm P F (N • a) e ≠ 0) :
    p * ordinary a ≤ ordinary (low k e) + p*ordinary (high k e) := by
  unfold chartTerm at ht
  rw [aeval_monomial] at ht
  let b (i : ℕ) := if i < k then N else p*N
  have hv : ∀ i ∈ e.support, ∀ d ∈ (F i).support, p*ordinary d ≤ b i := by
    intro i hi d hd
    unfold b
    split
    · rename_i hlt
      exact h.compressed _ hlt d hd
    · rename_i hge
      rw [h.independent _ (le_of_not_gt hge) (mem_range.mp (hs hi))] at hd
      have hh := ((Envelope.var (K:=K) r (fun _ => 1) (mem_range.mp (hs hi))).pow N).upper _ hd
      rw [mul_one] at hh
      exact Nat.mul_le_mul_left _ hh
  change (C (P.coeff e) * _).coeff _ ≠ 0 at ht
  rw [coeff_C_mul] at ht
  have hdeg := prod_degree e.support (fun i => (F i) ^ e i) (fun i => e i*b i)
    (fun i hi => pow_degree (hv i hi) _) (N • a) (mem_support_iff.mpr (right_ne_zero_of_mul ht))
  have hspl : ∑ i ∈ e.support, e i*b i =
      N * (ordinary (low k e) + p*ordinary (high k e)) := by
    rw [ordinary_sum, ordinary_sum, low, high, Finsupp.support_filter,
      Finsupp.support_filter, sum_filter, sum_filter, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hlt : i < k
    · simp [b, hlt, mul_comm]
    · simp [b, hlt, le_of_not_gt hlt]; ring
  rw [hspl, map_nsmul, smul_eq_mul, mul_left_comm] at hdeg
  exact Nat.le_of_mul_le_mul_left hdeg h.positive

/-- Cost expressed without division, valid for arbitrary coefficients. -/
theorem recover (h : Chart marks r k p N F c) (hkr : k ≤ r)
    {P : MP K} (hs : Uses r P) {a : Exp} (ha : a ∈ P.support) (hl : low k a = 0) :
    ∃ b : Exp, b.support ⊆ range k ∧
      (∃ e ∈ P.support, (p-1)*ordinary b + p*ordinary a ≤ p*ordinary e) ∧
      aeval (powSums (r-k) c) (hasse b P) ≠ 0 := by
  obtain ⟨b,hb,⟨e,he,hel,ht⟩,hne⟩ :=
    chart_survives hkr hs _ _ (h.pure_nonzero hs ha hl)
  refine ⟨b,hb,⟨e,he,?_⟩,h.separates _ ?_ hne⟩
  · have hd := h.degree (hs _ he) ht
    have hsplit := congrArg ordinary (split_exp k e)
    rw [map_add, hel] at hsplit
    rw [hel] at hd
    rw [← hsplit, mul_add, Nat.sub_mul, Nat.one_mul]
    by_cases hp : p = 0
    · simp [hp]
    · have := Nat.le_mul_of_pos_left (ordinary b) (Nat.pos_of_ne_zero hp)
      omega
  · intro d hd
    exact (Finsupp.support_mono (show d ≤ d+b from le_self_add)).trans
      (hs _ (hasse_support hd))

end Chart
end ABCHeight.Interpolation
