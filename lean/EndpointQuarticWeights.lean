import Mathlib.Tactic

/-!
Numerical inequalities for two distinct approximants to the
same algebraic target at 11. The Subspace Theorem and the
geometry of the relation space are used in the written proof.
-/

namespace EndpointQuarticWeights

open Finset

/-- A common least weighted order is bounded by the vanishing
order on the diagonal. The displayed hypotheses encode the degree
eight of the target and the relative height cutoff. -/
theorem diagonal_cost {u v d e w r : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (hK : v ≤ 2*u) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hdeg : 8*r ≤ d+e) (hw : w ≤ v*r) :
    4*w ≤ u*d + v*e := by
  linarith only [hw, mul_le_mul_of_nonneg_right hK hr,
    mul_le_mul_of_nonneg_left hdeg hu.le, mul_le_mul_of_nonneg_right hv he]

/-- At degree multipliers c, the omitted block contains at least
the fraction (1−1/c)^2 of the full rectangle. -/
theorem omitted_box {c d e : ℝ} (hc : 1 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (c-1)^2*((c*d+1)*(c*e+1)) ≤ c^2*((c*d+1-d)*(c*e+1-e)) := by
  nlinarith only [mul_nonneg (show 0 ≤ c*(c-1) by nlinarith) (add_nonneg hd he),
    show 1 ≤ c by exact hc]

theorem relation_weight {δ c N M D w : ℝ}
    (hδ : 0 ≤ δ) (hcut : δ < 2/5) (hc : 1 ≤ c)
    (hsize : 2*(2-δ) < c*(2-5*δ))
    (hN : 0 < N) (hM : 0 ≤ M) (hD : 0 < D)
    (hbox : (c-1)^2*N ≤ c^2*M) (hw : 4*w ≤ D) :
    (δ/2)*c*D*(N-M) - (1-δ/2)*(D-2*w)*M < 0 := by
  have hc' : 0 < c := by linarith
  have hbox' : c*(N-M) ≤ 2*N := by
    apply le_of_mul_le_mul_left _ hc'
    linarith only [hbox,hN]
  have hmain : 4*δ*N < (2-δ)*M := by
    have h1 := mul_lt_mul_of_pos_right hsize hN
    have h2 := mul_le_mul_of_nonneg_left hbox' (show 0 ≤ 2-δ by linarith)
    apply lt_of_mul_lt_mul_left _ hc'.le
    linarith only [h1,h2]
  have hh : 0 ≤ 2-δ := by linarith
  linarith only [mul_lt_mul_of_pos_right hmain hD,
    mul_le_mul_of_nonneg_left hbox' (show 0 ≤ δ*D by positivity),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ (2-δ)*M by positivity)]

/-- Bidegree L−1. The first term is the contribution of the
zeroth generator. The sum pairs all remaining generators with
their respective adjacent syzygies. -/
theorem quartic_dimension (L : ℤ) (k : ℕ) :
    L*(L-4*(k:ℤ)) + ∑ j ∈ range k,
      ((L-4*((j:ℤ)+1))*(L-4*((k:ℤ)-(j+1))) -
       (L-4*((j:ℤ)+1))*(L-4*((k:ℤ)-j))) =
    L^2 - 8*(k:ℤ)*(k+1:ℤ) := by
  have aux (n : ℕ) : ∑ j ∈ range n, (4*(L-4*((j:ℤ)+1))) =
      4*n*L-8*(n:ℤ)*(n+1:ℤ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  have hs : ∀ j : ℕ, (L-4*((j:ℤ)+1))*(L-4*((k:ℤ)-(j+1))) -
       (L-4*((j:ℤ)+1))*(L-4*((k:ℤ)-j)) = 4*(L-4*((j:ℤ)+1)) :=
    fun j => by ring
  simp_rw [hs]
  rw [aux]
  ring

/-- At deficit δ = s² use k/L tending to s/4. The resulting
leading weight vanishes exactly at the gcd exponent 4s. -/
theorem gcd_boundary (s : ℝ) :
    s^2/2 + (1-s^2)*(8*(s/4)^2) =
      (1-8*(s/4)^2)*(s/4)*(4*s) := by ring

theorem gcd_gain {s z : ℝ} (hs : 0 < s) (hc : s^2 < 2/5) (hz : 4*s < z) :
    s^2/2 + (1-s^2)*(8*(s/4)^2) -
      (1-8*(s/4)^2)*(s/4)*z < 0 := by
  rw [gcd_boundary,sub_neg]
  exact mul_lt_mul_of_pos_left hz
    (mul_pos (by nlinarith) (by positivity))

end EndpointQuarticWeights

#print axioms EndpointQuarticWeights.relation_weight
#print axioms EndpointQuarticWeights.quartic_dimension
#print axioms EndpointQuarticWeights.gcd_gain
