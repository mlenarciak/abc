import WittArcDiff
import Mathlib.Algebra.Ring.GeomSum

/-! # The polynomial Witt arc with two parameters -/

noncomputable section

namespace ABCHeight.WittArc

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k l : Type*} [CommRing k] [CommRing l]

/-- A finite geometric series perturbed by a free Witt vector. -/
def L (h : ℕ) (t u : k) (R : WittVector p k) : WittVector p k :=
  (∑ j ∈ Finset.range (h+1), (p : WittVector p k)^j * teichmuller p (t^(h-j))) +
    teichmuller p u * R

theorem L_map (f : k →+* l) (h : ℕ) (t u : k) (R : WittVector p k) :
    WittVector.map f (L h t u R) = L h (f t) (f u) (WittVector.map f R) := by
  simp only [L, map_add, map_mul, map_sum, map_pow, map_natCast, map_teichmuller]

theorem L_zero (h : ℕ) (u : k) (R : WittVector p k) :
    L h 0 u R = (p : WittVector p k)^h + teichmuller p u * R := by
  unfold L
  rw [Finset.sum_eq_single h]
  · rw [Nat.sub_self, pow_zero, map_one, mul_one]
  · intro j hj ne
    rw [Finset.mem_range] at hj
    rw [zero_pow (show h-j ≠ 0 by omega), teichmuller_zero, mul_zero]
  · intro nh
    exact (nh (Finset.mem_range.mpr (Nat.lt_succ_self h))).elim

theorem L_telescoping (h : ℕ) (t : k) (R : WittVector p k) :
    L h t (t^(h+1)) R * (teichmuller p t - p) =
      teichmuller p (t^(h+1)) * (1 + (teichmuller p t - p) * R) - (p : WittVector p k)^(h+1) := by
  have he := geom_sum₂_mul (p : WittVector p k) (teichmuller p t) (h+1)
  simp only [Nat.add_sub_cancel] at he
  unfold L
  simp only [map_pow]
  linear_combination -he

variable [CharP k p]

theorem L_zero_coeff (h : ℕ) (u : k) (R : WittVector p k) (j : ℕ) (hj : j ≤ h) :
    (L h 0 u R).coeff j = (if j = h then 1 else 0) + u^(p^j) * R.coeff j := by
  have he : ∀ i < j, ((p : WittVector p k)^h).coeff i = (0 : WittVector p k).coeff i := by
    intro i hi
    rw [zero_coeff, coeff_p_pow_eq_zero _ _ (ne_of_lt (lt_of_lt_of_le hi hj))]
  have hh := add_coeff_diff _ _ (teichmuller p u * R) _ he
  rw [zero_add, scale_coeff, zero_coeff, sub_zero] at hh
  rw [L_zero, sub_eq_iff_eq_add.mp hh]
  split
  · subst j
    rw [coeff_p_pow]
  · rename_i hne
    rw [coeff_p_pow_eq_zero _ _ hne]

theorem L_zero_low (h : ℕ) (u : k) (R : WittVector p k) (j : ℕ) (hj : j < h) :
    (L h 0 u R).coeff j = u^(p^j) * R.coeff j := by
  rw [L_zero_coeff _ _ _ _ hj.le, ite_eq_right hj.ne, zero_add]

theorem L_zero_top (h : ℕ) (u : k) (R : WittVector p k) (hr : R.coeff h = 0) :
    (L h 0 u R).coeff h = 1 := by
  rw [L_zero_coeff _ _ _ _ (le_refl h), ite_eq_left rfl, hr, mul_zero, add_zero]

end ABCHeight.WittArc
