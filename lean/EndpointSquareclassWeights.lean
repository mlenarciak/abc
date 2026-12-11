import Mathlib.Tactic

/-!
Weight comparisons used in the proof of independence of the squareclasses
at the 11-adic endpoint. The matrix and approximation arguments are written.
-/

namespace EndpointSquareclassWeights

/-- Rounding L₁ to the nearest integer to 2B₂/B₁ leaves at least
three halves of B₁ for the last coordinate. -/
theorem pair_saving {B₁ B₂ L : ℝ} (h : B₁ ≤ B₂)
    (hr : |L*B₁-2*B₂| ≤ B₁/2) :
    3*B₁/2 ≤ 2*min ((L+1)*B₁) (3*B₂) - (L*B₁+2*B₂) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hr
  rcases min_choice ((L+1)*B₁) (3*B₂) with hm | hm <;> rw [hm] <;> linarith

/-- In a two-column group the selected multiples of the product
of bottom forms leave at least one eighth of each retained block. -/
theorem bottom_fraction {L R j d k g : ℕ} (hR : 16*R ≤ L)
    (hj : 2*j ≤ L) (hg : g ≤ k) (hd : 4*k*d ≤ L) :
    d*g ≤ L-R-j ∧ L-R-j+1 ≤ 8*(L-R-j-d*g+1) := by
  have hh : 4*(d*g) ≤ L := by
    nlinarith only [Nat.mul_le_mul_right d hg, hd]
  omega

/-- Product saving for an arbitrary number of groups. -/
theorem total_saving {K R d N J : ℝ} (k : ℕ) (hN : 0 < N)
    (hc : 16^k*(K*R) < 2*(d+1)) (hfrac : N ≤ 16^k*J)
    (hd : 0 ≤ d) :
    N*(K*R) - J*(2*(d+1)) < 0 := by
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 16^k by positivity)
  linarith only [mul_lt_mul_of_pos_left hc hN,
    mul_le_mul_of_nonneg_right hfrac (show 0 ≤ 2*(d+1) by linarith)]

/-- A graph with e/v at least two and at least (e/v)(e/v−1)²
distinct vertices at depth three satisfies e³ ≤ 4 v⁴. -/
theorem graph_exponent {e v : ℝ} (hv : 0 < v) (hd : 2 ≤ e/v)
    (hlevel : e/v*(e/v-1)^2 ≤ v) :
    e^3 ≤ 4*v^4 := by
  have h : (e/v)^3 ≤ 4*v := by
    have hs : (e/v)^2 ≤ 4*(e/v-1)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ e/v by linarith), hlevel]
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  linarith

end EndpointSquareclassWeights

#print axioms EndpointSquareclassWeights.pair_saving
#print axioms EndpointSquareclassWeights.bottom_fraction
#print axioms EndpointSquareclassWeights.total_saving
#print axioms EndpointSquareclassWeights.graph_exponent
