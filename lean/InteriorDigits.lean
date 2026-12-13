import Mathlib.Tactic

/-!
Selected finite steps of the interior-digit argument. These include the
Sylvester index bound on every permutation term before specialization
and the shifted triangle cost.
-/

namespace InteriorDigits

open Finset

/-- Two-sided discrete slope for the squared positive part. -/
def cup (t : ℤ) := max (2*t-1) 0

lemma cup_formula (t : ℤ) :
    cup t = (max t 0)^2 - (max (t-1) 0)^2 := by
  unfold cup
  by_cases h : t ≤ 0
  · rw [max_eq_right (by omega : 2*t-1 ≤ 0),max_eq_right h,
      max_eq_right (by omega : t-1 ≤ 0)]
    norm_num
  · rw [max_eq_left (by omega : 0 ≤ 2*t-1),max_eq_left (by omega : 0 ≤ t),
      max_eq_left (by omega : 0 ≤ t-1)]
    ring

lemma cup_sum (n : ℕ) {b : ℤ} (hb : 0 ≤ b) (hbn : b ≤ n) :
    ∑ i : Fin n, cup (b-i.val) = b^2 := by
  let f : ℕ → ℤ := fun i => (max (b-i) 0)^2
  calc
    _ = ∑ i ∈ range n, (f i - f (i+1)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i _
      unfold f
      rw [cup_formula]
      push_cast
      congr 3
      ring
    _ = _ := by
      rw [sum_range_sub']
      unfold f
      rw [Nat.cast_zero,sub_zero,max_eq_left hb,max_eq_right (by omega : b-n ≤ 0)]
      ring

/-- The selected columns may be completely arbitrary subject to being
used exactly once. Right-hand rows are the derivative rows. -/
theorem sylvester_index (a : ℕ) (n : ℤ)
    (hn : 1 ≤ n) (ha : n ≤ a)
    (e : (Fin (a-1) ⊕ Fin a) ≃ Fin (2*a-1)) :
    n*(n-1) ≤
      (∑ j : Fin (a-1), max (n+j.val-(e (.inl j)).val) 0) +
      (∑ j : Fin a, max (n-1+j.val-(e (.inr j)).val) 0) := by
  have ht := e.sum_comp (fun i => cup (2*n-1-i.val))
  rw [cup_sum _ (by omega : 0 ≤ 2*n-1) (by omega), Fintype.sum_sum_type] at ht
  have h1 :
      ∑ j : Fin (a-1), cup (2*n-1-(e (.inl j)).val) ≤
        ∑ j : Fin (a-1), (cup (n-1-j.val) + 2 * max (n+j.val-(e (.inl j)).val) 0) :=
    sum_le_sum (by intro j _; unfold cup; omega)
  have h2 :
      ∑ j : Fin a, cup (2*n-1-(e (.inr j)).val) ≤
        ∑ j : Fin a, (cup (n-j.val) + 2 * max (n-1+j.val-(e (.inr j)).val) 0) :=
    sum_le_sum (by intro j _; unfold cup; omega)
  rw [sum_add_distrib,← mul_sum,cup_sum _ (by omega : 0 ≤ n-1) (by omega)] at h1
  rw [sum_add_distrib,← mul_sum,cup_sum _ (by omega : 0 ≤ n) ha] at h2
  linarith

/-- Leading cost of the translated triangle. -/
theorem triangle (s u L : ℝ) :
    s*u^3 + (1-s)*(1-u)^2*(2+u) - L =
    u^3 + (1-s)*(2-3*u) - L := by ring

end InteriorDigits

#print axioms InteriorDigits.sylvester_index
#print axioms InteriorDigits.triangle
