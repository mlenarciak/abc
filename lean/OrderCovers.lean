import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Discrete partial summation for the prefix estimate in orders-and-progressions.tex.
The valuation estimate from weighted interpolation is a written input.
-/

namespace OrderCovers
open Finset

private theorem prefix_step {x y g h : ℝ} (hg : 0 ≤ g) (hgh : g ≤ h)
    (hx : 0 ≤ x) (hxy : x < y) (hz : x = 0 → g = 0)
    (s : ℕ) (hs : s = 1 ∨ s = 2) :
    h*(y-x)/y^(s+1) + h/y^s ≤ g/x^s + 2*(h-g)/y^s := by
  have hy : 0 < y := hx.trans_lt hxy
  rcases hx.eq_or_lt with hz0|hx'
  · have hx0 := hz0.symm
    rw [hx0,hz hx0,zero_div,sub_zero,sub_zero,zero_add]
    apply le_of_eq
    rw [pow_succ]
    field_simp
    ring
  have dh : 0 ≤ h-g := sub_nonneg.mpr hgh
  rcases hs with rfl|rfl
  · have a : 0 ≤ g*(y-x)^2 := by positivity
    have b : 0 ≤ (h-g)*x^2 := by positivity
    rw [pow_succ]
    field_simp
    linarith only [a,b]
  · have a : 0 ≤ g*(y-x)*(y^2+x*y-x^2) := by
      have hyx : 0 ≤ y-x := sub_nonneg.mpr hxy.le
      have hxy2 : 0 ≤ y^2+x*y-x^2 := by nlinarith
      positivity
    have b : 0 ≤ (h-g)*x^3 := by positivity
    rw [pow_succ]
    field_simp
    linarith only [a,b]

theorem prefix_sum (P G : ℕ → ℝ)
    (hP : P 0 = 0) (hG : G 0 = 0)
    (s : ℕ) (hs : s = 1 ∨ s = 2)
    (r : ℕ) (hp : ∀ i < r, P i < P (i+1))
    (hg : ∀ i < r, G i ≤ G (i+1)) :
    (∑ i ∈ range r, G (i+1)*(P (i+1)-P i)/P (i+1)^(s+1))
      + G r/P r^s ≤ ∑ i ∈ range r, 2*(G (i+1)-G i)/P (i+1)^s := by
  induction r with
  | zero => simp [hG]
  | succ r ih =>
    have hpp : ∀ i ≤ r, 0 ≤ P i ∧ 0 ≤ G i ∧ (P i = 0 → G i = 0) := by
      intro i hi
      induction i with
      | zero => simp [hP,hG]
      | succ i ih' =>
        obtain ⟨p,g,_⟩ := ih' (by omega)
        have u := hp i (by omega)
        have v := hg i (by omega)
        exact ⟨p.trans u.le, g.trans v, fun he => (ne_of_gt (p.trans_lt u) he).elim⟩
    obtain ⟨p,g,z⟩ := hpp r le_rfl
    have e := prefix_step g (hg r (by omega)) p (hp r (by omega)) z s hs
    have old := ih (fun i hi => hp i (by omega)) (fun i hi => hg i (by omega))
    rw [sum_range_succ,sum_range_succ]
    linarith only [e,old]

end OrderCovers

#print axioms OrderCovers.prefix_sum
