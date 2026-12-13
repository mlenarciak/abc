module

/- Sharp support tradeoff for a shared position and an output mask.
The metric input is the ordinary quadrilateral inequality. -/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ABCHeight.Grouped

@[expose] public section

/-- Two alternatives forced by a circular cap, in the coordinates
p = 2g−1, q = 2h−1 and s = 2α−1. -/
theorem alternatives {k p q s : ℝ} (hk : 1 < k)
    (hp : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hh : 0 ≤ q+s)
    (hc : p^2+q^2 ≤ 1+s^2) :
    p-s ≤ k*(1-q) ∨ (k-1)*(q+s) ≤ (k+1)*(1-p) := by
  by_cases hx : p-s ≤ k*(1-q)
  · exact Or.inl hx
  right
  have hk' : 0 ≤ k := by linarith
  have hy : 0 < 1+q := by linarith
  have hz : 0 ≤ 1-p+q+s := by linarith
  have hd : 0 < p-s :=
    (mul_nonneg hk' (sub_nonneg.mpr hq')).trans_lt (lt_of_not_ge hx)
  have he : k*(p+s) ≤ 1+q := by
    apply le_of_mul_le_mul_left _ hd
    have hu := mul_le_mul_of_nonneg_left hc hk'
    have hv := mul_le_mul_of_nonneg_right (le_of_not_ge hx) hy.le
    linear_combination hu + hv
  apply le_of_mul_le_mul_left _ hy
  have hu := mul_le_mul_of_nonneg_left hc hk'
  have hv := mul_le_mul_of_nonneg_left he hz
  linear_combination hu + hv

/-- Worst of the wire comparison and the sum of grouped hit errors.
All four quantities are logarithms, and constant factors cancel. -/
theorem hit_budget {α g h k x t u : ℝ} (hk : 1 < k) (hx : 0 ≤ x)
    (hg : g ≤ 1) (hh : h ≤ 1) (hh' : 1/2 ≤ h) (he : 1-α ≤ h)
    (hc : (2*g-1)^2 + (2*h-1)^2 ≤ 1+(2*α-1)^2)
    (hmask : k*x ≤ u+t) (herror : (k+1)*t ≤ (k-1)*x) :
    g*x + h*(u+t) ≤ max (α*x+u+t) (x+h*u+(1-α)*t) := by
  rcases alternatives hk (by linarith) (by linarith) (by linarith) (by linarith) hc with
    hu|hv
  · apply le_max_of_le_left
    have hw := mul_le_mul_of_nonneg_right hu hx
    have hz := mul_le_mul_of_nonneg_right hmask (sub_nonneg.mpr hh)
    linear_combination hw/2 + hz
  · apply le_max_of_le_right
    have hk' : 0 < k+1 := by linarith
    apply le_of_mul_le_mul_left _ hk'
    have hw := mul_le_mul_of_nonneg_right hv hx
    have hz := mul_le_mul_of_nonneg_right herror (sub_nonneg.mpr he)
    linear_combination hw/2 + hz

/-- The decoder discrepancy scale r=2^b, m=2^(100b), rd=m². -/
theorem benchmark_scale {α g h b : ℝ} (hb : 0 ≤ b)
    (hg : g ≤ 1) (hh : h ≤ 1) (hh' : 1/2 ≤ h) (he : 1-α ≤ h)
    (hc : (2*g-1)^2 + (2*h-1)^2 ≤ 1+(2*α-1)^2) :
    g*(100*b) + h*(199*b+b) ≤
      max (α*(100*b)+199*b+b) (100*b+h*(199*b)+(1-α)*b) :=
  hit_budget (k := 2) (by norm_num) (by linarith) hg hh hh' he hc
    (by linarith) (by linarith)

end
end ABCHeight.Grouped

#print axioms ABCHeight.Grouped.alternatives
#print axioms ABCHeight.Grouped.hit_budget
#print axioms ABCHeight.Grouped.benchmark_scale
