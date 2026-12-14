import ABCHeight.Interpolation.ScaleTaylor

/-! # Extracting a surviving coefficient from the low variables -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

def low (k : ℕ) (e : Exp) : Exp := e.filter (fun i => i < k)
def high (k : ℕ) (e : Exp) : Exp := e.filter (fun i => ¬i < k)

lemma split_exp (k : ℕ) (e : Exp) : low k e + high k e = e :=
  Finsupp.filter_add_filter_not _ _

lemma low_support (k : ℕ) (e : Exp) : (low k e).support ⊆ range k := by
  rw [low, Finsupp.support_filter]
  exact fun _ h => mem_range.mpr (mem_filter.mp h).2

lemma low_disjoint_high (k : ℕ) (e : Exp) :
    Disjoint (low k e).support (high k e).support := by
  rw [disjoint_left, low, high, Finsupp.support_filter, Finsupp.support_filter]
  exact fun _ h h' => (mem_filter.mp h').2 (mem_filter.mp h).2

lemma low_eq_zero {k : ℕ} {e : Exp} :
    low k e = 0 ↔ ∀ i < k, e i = 0 := Finsupp.filter_eq_zero_iff _ _

lemma high_eq_zero {k : ℕ} {e : Exp} :
    high k e = 0 ↔ e.support ⊆ range k := by
  rw [high, Finsupp.filter_eq_zero_iff]
  constructor
  · intro h i hi
    exact mem_range.mpr (by_contra (fun he => Finsupp.mem_support_iff.mp hi (h i he)))
  · intro h i hi
    exact Finsupp.notMem_support_iff.mp fun he => hi (mem_range.mp (h he))

lemma ordinary_zero {e : Exp} (h : ordinary e = 0) : e = 0 := by
  rw [ordinary, Finsupp.weight_apply, Finsupp.sum] at h
  simp only [smul_eq_mul, mul_one, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  ext i
  by_cases hi : i ∈ e.support
  · exact h i hi
  · exact Finsupp.notMem_support_iff.mp hi

lemma ordinary_cancel {a b : Exp} (hle : a ≤ b) (ho : ordinary b ≤ ordinary a) : b = a := by
  obtain ⟨e, rfl⟩ := exists_add_of_le hle
  rw [map_add] at ho
  rw [ordinary_zero (show ordinary e = 0 by omega), add_zero]

lemma weight_low {k : ℕ} {e : Exp} (hs : e.support ⊆ range k) : weight e ≤ k*ordinary e := by
  rw [weight, ordinary, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [smul_eq_mul, smul_eq_mul, mul_one, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (mem_range.mp (hs hi))

lemma factor_low (k : ℕ) (e b : Exp) : factor k e b = factor k (low k e) b := by
  refine prod_congr rfl fun i hi => ?_
  rw [low, Finsupp.filter_apply, ite_eq_left (mem_range.mp hi)]

lemma factor_le {k : ℕ} {e b : Exp} (hs : b.support ⊆ range k)
    (h : factor k e b ≠ 0) : b ≤ e := by
  intro i
  by_contra! hlt
  have hi := hs (Finsupp.mem_support_iff.mpr (show b i ≠ 0 by omega))
  exact prod_ne_zero_iff.mp h i hi (Nat.choose_eq_zero_of_lt hlt)

lemma moment_survives (s : Finset Exp) (A : Exp → K) {k : ℕ}
    (h0 : ∑ e ∈ s with low k e = 0, A e ≠ 0) :
    ∃ b : Exp, b.support ⊆ range k ∧
      (∃ e ∈ s, low k e = b ∧ A e ≠ 0) ∧
      ∑ e ∈ s, (factor k e b : K) * A e ≠ 0 := by
  let t := s.image (low k)
  let G (b : Exp) := ∑ e ∈ s with low k e = b, A e
  have ht : (t.filter (fun b => G b ≠ 0)).Nonempty := by
    obtain ⟨e,he,_⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact ⟨0,mem_filter.mpr ⟨mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩,h0⟩⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ ordinary ht
  obtain ⟨hbt,hb0⟩ := mem_filter.mp hb
  obtain ⟨e,he,ha⟩ := exists_ne_zero_of_sum_ne_zero hb0
  obtain ⟨hes,hek⟩ := mem_filter.mp he
  have hbs : b.support ⊆ range k := hek ▸ low_support k e
  refine ⟨b,hbs,⟨e,hes,hek,ha⟩,?_⟩
  have hsplit : ∑ e ∈ s, (factor k e b : K) * A e =
      ∑ a ∈ t, (factor k a b : K) * G a := by
    rw [← sum_fiberwise_of_maps_to (show ∀ x ∈ s, low k x ∈ t from fun x hx => mem_image_of_mem _ hx)]
    refine sum_congr rfl fun a _ => ?_
    unfold G
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [factor_low, (mem_filter.mp hx).2]
  rw [hsplit, sum_eq_single_of_mem b hbt]
  · simpa [factor] using hb0
  intro a ha hne
  by_cases h : G a = 0
  · rw [h, mul_zero]
  have hz : factor k a b = 0 := by
    by_contra hn
    exact hne (ordinary_cancel (factor_le hbs hn) (hmax _ (mem_filter.mpr ⟨ha,h⟩)))
  rw [hz, Nat.cast_zero, zero_mul]

end ABCHeight.Interpolation
