import ABCHeight.Interpolation.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous diagonal interpolation

The term x of the sparse input represents B^(a-size k x) z^x.
On putting z_i = B+t, all terms on the same axis contribute to a
single binomial moment for the coefficient at t^j.

In the induction take the smallest exponent b of the final variable.
If j is the global first Taylor order on that diagonal, each nonempty
axis has width at least j. The coefficient at z_k^b thus has a common
factor B^j. Cancelling just this factor suffices for the bound.
-/

noncomputable section
namespace ABCHeight.Interpolation

open Finset
open scoped Classical

variable {K : Type*} [CommRing K]

def axis (s : Finset Tuple) (i : ℕ) (x : Tuple) : Finset Tuple :=
  s.filter (fun y => put i y 0 = put i x 0)

def axisJet (s : Finset Tuple) (c : Tuple → K) (i : ℕ) (x : Tuple) (j : ℕ) : K :=
  moment (axis s i x) c (fun y => y i) j

def DiagonalCaps (s : Finset Tuple) (c : Tuple → K) (D : ℕ → ℕ)
    (k r a : ℕ) : Prop :=
  ∀ i < k, ∀ x ∈ s, ∀ j, axisJet s c i x j ≠ 0 →
    a ≤ size k (put i x 0) + D i + r*j

private lemma axis_eq {x y : Tuple} {i j : ℕ}
    (h : put i y 0 = put i x 0) (hne : j ≠ i) : y j = x j := by
  simpa only [put, ite_eq_right hne] using congrFun h j

private lemma last_size {k : ℕ} {x y : Tuple} (h : put k y 0 = put k x 0) :
    size k y = size k x :=
  sum_congr rfl fun _ hj => axis_eq h (mem_range.mp hj).ne

private lemma trim_size {k : ℕ} (x : Tuple) :
    size (k+1) (put k x 0) = size k x := by
  unfold size
  rw [sum_range_succ, show put k x 0 k = 0 from ite_eq_left rfl, add_zero]
  exact sum_congr rfl fun _ hi => ite_eq_right (mem_range.mp hi).ne

private lemma size_step (k : ℕ) (x : Tuple) :
    size (k+1) x = size k x + x k := sum_range_succ x k

theorem axis_nonzero {s : Finset Tuple} {c : Tuple → K}
    (hc : ∀ x ∈ s, c x ≠ 0) (k : ℕ) (x : Tuple) (hx : x ∈ s) :
    ∃ j, axisJet s c k x j ≠ 0 := by
  have hn : (axis s k x).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨y, hy, hmax⟩ := (axis s k x).exists_max_image (fun z => z k) hn
  refine ⟨y k, ?_⟩
  unfold axisJet moment
  rw [sum_eq_single_of_mem y hy]
  · simpa only [Nat.choose_self, Nat.cast_one, mul_one] using hc y (mem_filter.mp hy).1
  · intro z hz hne
    have hc' : put k z 0 = put k y 0 :=
      (mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm
    have hlt : z k < y k := by
      refine lt_of_le_of_ne (hmax z hz) fun he => hne ?_
      funext i
      by_cases h : i = k
      · exact h.symm ▸ he
      · exact axis_eq hc' h
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

private lemma width_at {s : Finset Tuple} {c : Tuple → K}
    (hc : ∀ x ∈ s, c x ≠ 0) {k a b j : ℕ}
    (hsize : ∀ x ∈ s, size (k+1) x ≤ a) (hm : ∀ x ∈ s, b ≤ x k)
    (hprev : ∀ t < j, ∀ x ∈ s, axisJet s c k x t = 0) :
    ∀ x ∈ s, size k x + b + j ≤ a := by
  intro x hx
  have hex := axis_nonzero hc k x hx
  let m := Nat.find hex
  have hfirst : axisJet s c k x m ≠ 0 := Nat.find_spec hex
  have hle : j ≤ m := le_of_not_gt fun h => hfirst (hprev m h x hx)
  obtain ⟨y, hy, hspan⟩ := moment_width (axis s k x) c (fun z => z k) m b
    (fun z hz => hm z (mem_filter.mp hz).1) hfirst
    (fun t ht => not_ne_iff.mp (Nat.find_min hex ht))
  have h := hsize y (mem_filter.mp hy).1
  rw [size_step, last_size (mem_filter.mp hy).2] at h
  omega

private lemma restrict_caps {s : Finset Tuple} {c : Tuple → K} {D : ℕ → ℕ}
    {k r a : ℕ} (hs : DiagonalCaps s c D (k+1) r a) (b j : ℕ) :
    DiagonalCaps (s.filter fun x => x k = b) c D k r (a - (b+j)) := by
  intro i hi x hx t ht
  obtain ⟨hxs, he⟩ := mem_filter.mp hx
  have hf : axis (s.filter fun z => z k = b) i x = axis s i x := by
    ext z
    simp only [axis, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · exact fun h => ⟨⟨h.1, (axis_eq h.2 hi.ne').trans he⟩, h.2⟩
  unfold axisJet at ht
  rw [hf] at ht
  have h := hs i (by omega) x hxs t ht
  rw [size_step, show put i x 0 k = b from (ite_eq_right hi.ne').trans he] at h
  omega


/-- Simultaneous diagonal bound for arbitrary nonuniform caps.
The coefficient ring may have arbitrary characteristic. -/
theorem diagonal_interpolation {k r a D₀ : ℕ} (D : ℕ → ℕ)
    (s : Finset Tuple) (c : Tuple → K)
    (hr : 1 ≤ r) (hn : s.Nonempty) (hc : ∀ x ∈ s, c x ≠ 0)
    (hsize : ∀ x ∈ s, size k x ≤ a)
    (hB : ∀ x ∈ s, a ≤ size k x + D₀)
    (hs : DiagonalCaps s c D k r a) :
    a ≤ r * D₀ + ∑ i ∈ range k, D i := by
  induction k generalizing s a D₀ with
  | zero =>
    obtain ⟨x, hx⟩ := hn
    have h := hB x hx
    simpa [size] using h.trans (show size 0 x + D₀ ≤ r * D₀ + ∑ i ∈ range 0, D i by
      simpa [size] using Nat.mul_le_mul_right D₀ hr)
  | succ k ih =>
    obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun z => z k) hn
    let b := x k
    have hb : ∀ y ∈ s, b ≤ y k := hmin
    have hex : ∃ t, ∃ y ∈ s, axisJet s c k y t ≠ 0 := by
      obtain ⟨t, ht⟩ := axis_nonzero hc k x hx
      exact ⟨t, x, hx, ht⟩
    let j := Nat.find hex
    have hprev : ∀ t < j, ∀ y ∈ s, axisJet s c k y t = 0 := by
      intro t ht y hy
      by_contra he
      exact Nat.find_min hex ht ⟨y, hy, he⟩
    have hw := width_at hc hsize hb hprev
    obtain ⟨y, hy, hjet⟩ := Nat.find_spec hex
    have hdiag := hs k (Nat.lt_succ_self k) y hy j hjet
    rw [trim_size] at hdiag
    have hbj : b+j ≤ D k + r*j := by have := hw y hy; omega
    have hsub : j ≤ D₀ := by
      have h := hB x hx
      rw [size_step, show x k = b from rfl] at h
      have := hw x hx
      omega
    have hn' : (s.filter fun z => z k = b).Nonempty :=
      ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    have h := ih (a := a-(b+j)) (D₀ := D₀-j) _ hn'
      (fun z hz => hc z (mem_filter.mp hz).1)
      (fun z hz => by have := hw z (mem_filter.mp hz).1; omega)
      (fun z hz => by
        have h := hB z (mem_filter.mp hz).1
        rw [size_step, (mem_filter.mp hz).2] at h
        omega)
      (restrict_caps hs b j)
    have hmul : r * (D₀-j) + r*j = r*D₀ := by rw [← mul_add, Nat.sub_add_cancel hsub]
    rw [sum_range_succ]
    omega

end ABCHeight.Interpolation
