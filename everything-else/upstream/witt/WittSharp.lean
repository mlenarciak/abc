import WittClear
import WittArcTail
import WittBoundaryWitness
import WittEndMain
import WittSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A sharp bound for the highest Witt coordinate

For two expressions of the same polynomial function in mutually inverse
principal units, the sum of the two weighted degrees controls the degree
in the highest coordinate. The coefficient is the length of the Witt vectors.
-/

noncomputable section

open Polynomial Filter
namespace ABCHeight.WittArc

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m D i : ℕ} {Q R : MP k}

/-- Each term in a layer leaves a detectable coefficient on the boundary.
An upper bound on the indices must accommodate that coefficient. -/
theorem index_floor (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ D)
    {d : Exp} (hq : d ∈ Q.support) (hi : wt p d = i) :
    (h+1)*(p^h * d h) ≤ D := by
  let A := layer p Q i
  have hs : ∀ e ∈ A.support, Fits (h+1) e :=
    fun e he => hQ e ((mem_layer _ _ _ _).mp he).1
  have hw : ∀ e ∈ A.support, wt p e = i :=
    fun e he => ((mem_layer _ _ _ _).mp he).2
  obtain ⟨Z, hz⟩ := boundary_witness hs hw ((mem_layer _ _ _ _).mpr ⟨hq, hi⟩)
  let b := i - p^h * d h
  have he : b + p^h * d h = i := Nat.sub_add_cancel (hi ▸ top_part_le p h d)
  by_contra! hh
  have hlt : (h+1)*b + D < (h+1)*i := by
    conv_rhs => rw [← he, mul_add]
    exact Nat.add_lt_add_left hh _
  have hz0 : rowPoly (plane h A Z) (h+1) ((h+1)*b) = 0 := by
    apply Polynomial.funext
    intro z
    rw [row_eval, eval_zero]
    exact (curve_order hQ hd Z z).1 _ hlt
  apply hz
  change ((plane h A Z).map (evalRingHom 0)).coeff b = 0
  rw [← row_boundary _ (h+1), hz0, coeff_zero]

private def budget (s i D : ℕ) : ℕ :=
  if D ≤ s*i then (s*i-D)/s + 1 else 0

private theorem profile_small (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ D)
    (Z : WittVector p k) :
    Small (budget (h+1) i D)
      (fun z => z * profileFun p (initial p D i (chart p h Q i)) Z z) := by
  let A := plane h (layer p Q i) Z
  unfold budget
  split
  next hle =>
    refine ⟨X * rowPoly A (h+1) ((h+1)*i-D), ?_, fun z => ?_⟩
    · apply natDegree_mul_le.trans
      rw [natDegree_X, add_comm]
      exact Nat.add_le_add_right (row_degree A _ _ (by omega)) _
    · have hp := (curve_order hQ hd Z z).2
      rw [ite_eq_left hle] at hp
      rw [eval_mul, eval_X, row_eval, hp]
  next hgt =>
    refine ⟨0, by simp, fun z => ?_⟩
    have hp := (curve_order hQ hd Z z).2
    rw [ite_eq_right hgt] at hp
    simp only [eval_zero, ← hp, mul_zero]

private lemma combine {s D i a n m : ℕ} (htop : a+1 ≤ budget (s+1) i D)
    (hends : D + i ≤ n + m + a) :
    (s+2) * D ≤ (s+1)*(n+m) := by
  unfold budget at htop
  split at htop
  next hle =>
    have ha : a ≤ ((s+1) * i - D) / (s+1) := by omega
    have hc := (Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mp ha
    have hmul := Nat.mul_le_mul_left (s+1) hends
    have hsum : a * (s+1) + D ≤ (s+1)*i := by omega
    nlinarith
  next => omega

/-- The projective comparison controls the whole index, including contributions
from lower Witt coordinates. -/
theorem index_ceiling (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R)
    {r : ℕ} {a : Exp} (ha : Active (weights p Q) (chart p h Q) r a) :
    (h+2) * Index p r a ≤ (h+1)*(n+m) := by
  have hw : ∀ i ∈ weights p Q, i ≤ n := weights_le hn
  have ho := chart_opposite hQ hm he
  have hl := leading_eventually p ⟨r, a, ha⟩
  have ht := tail_extraction (p := p) (I := weights p Q) (f := chart p h Q)
  obtain ⟨N, ⟨i, d, hlead⟩, hend, htail⟩ :=
    (hl.and ((endpoint hw ho).and ht)).exists
  have hd : ∀ e ∈ (chart p h Q i).support, Index p i e ≤ Index p i d :=
    fun e he' => (hlead.2 i e ⟨hlead.1.1, he'⟩).1
  have ha' := htail i d hlead _ (profile_small hQ hd)
  exact (Nat.mul_le_mul_left (h+2) (hlead.2 r a ha).1).trans
    (combine ha' (hend i d hlead))

/-- The sum of the two weights is at least the length times the weighted
exponent of the last coordinate. The ambient length is `h+2`. -/
theorem sharp (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R)
    {d : Exp} (hd : d ∈ Q.support) :
    (h+2) * (p^h * d h) ≤ n + m := by
  let i := wt p d
  let S := (chart p h Q i).support
  let H := fun e => Index p i e
  have hi : i ∈ weights p Q := Finset.mem_image_of_mem _ hd
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha, hmax⟩ := S.exists_max_image H hs
    have low := index_floor hQ hmax hd (show wt p d = i from rfl)
    have high := index_ceiling hQ hn hm he (r := i) (a := a) ⟨hi, ha⟩
    apply (mul_le_mul_iff_right₀ (Nat.succ_pos h)).mp
    rw [mul_left_comm (h+1) (h+2)]
    exact (Nat.mul_le_mul_left (h+2) low).trans high
  · have hzero : ∀ e ∈ S, H e ≤ 0 := fun e he' => False.elim (hs ⟨e, he'⟩)
    have low := index_floor hQ hzero hd (show wt p d = i from rfl)
    have hz : p ^ h * d h = 0 := by
      by_contra! hne
      exact (Nat.not_lt_of_ge low) (Nat.mul_pos (Nat.succ_pos h) (Nat.pos_of_ne_zero hne))
    rw [hz, mul_zero]
    exact Nat.zero_le _

end ABCHeight.WittArc
