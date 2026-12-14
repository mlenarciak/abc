import HarmonicComparison
import ABCHeight.Interpolation.ThreeMarks

/-!
# From translated polynomials to the length bounds

The Witt argument supplies `Initial` and `Charts`. The latter asks for a
polynomial at each index, with upper bounds on its degrees before and
after the three specified translations. No interpolation estimate is
assumed. This file derives the bound with floors from the polynomial
data and connects it to the four length comparisons.
-/

open Finset MvPolynomial Real
open ABCHeight.Interpolation

namespace ABCHeight.Length

noncomputable section

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- At each index the weight is `L` and the range of ordinary degrees has
width at most `w`. The quantities `m`, `N` and `d` are normalized. The
positive multiplier `scale` converts integer weights to the same units. -/
def Charts (c : Fin 3 → K) (d : ℕ → ℝ) (n : ℕ) (v u : ℝ) : Prop :=
  ∀ j : ℕ, 4 ≤ j → j ≤ n →
    ∃ (m N scale : ℝ) (P : BPoly K) (L D₀ D₁ a w : ℕ),
      d j - 3*v ≤ 2*m ∧ 2*m ≤ d j ∧
      (j:ℝ) * d j ≤ partialSum d j + 2*N ∧
      0 < scale ∧ N ≤ 3*m + scale * L ∧
      scale * D₀ ≤ d j - 2*m ∧ scale * D₁ ≤ d j + u - 2*m ∧ scale * w ≤ v ∧
      P ≠ 0 ∧ bUses (j-3) P ∧ IsWeightedHomogeneous bWeight P L ∧
      degreeOf none P ≤ D₀ ∧
      (∀ i, degreeOf none (aeval (bMark (c i)) P) ≤ D₁) ∧
      (∀ e ∈ P.support, a ≤ ordinary e.some ∧ ordinary e.some ≤ a+w)

variable {d : ℕ → ℝ} {n : ℕ} {v u ε : ℝ} {c : Fin 3 → K}

private theorem from_nat {r L D₀ D₁ w W : ℕ}
    (h : (p-1)*L ≤ (p-1)*(r*D₁ + D₀*W) + (r/p^3)*p*w) :
    (L:ℝ) ≤ (r:ℝ)*D₁ + (W:ℝ)*D₀ + ((r/p^3:ℕ):ℝ)*p / (p-1) * w := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpos : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
  have hc : ((p:ℝ)-1)*L ≤ ((p:ℝ)-1)*((r:ℝ)*D₁ + (D₀:ℝ)*W) +
      ((r/p^3:ℕ):ℝ)*p*w := by
    have hc' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast [Nat.cast_sub hp.le] at hc'
    exact hc'
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  linarith only [hc]

theorem Charts.three (h : Charts c d n v u) (hc : IndependentMarks p c) :
    ThreeShifts d n p v u := by
  intro j hj hn
  obtain ⟨m, N, s, P, L, D₀, D₁, a, w, hm, hm', hl, hs, hu, h₀, h₁, hw,
    hz, hr, wh, hb, ht, hd⟩ := h j hj hn
  have hpn := (Fact.out : p.Prime).one_lt
  have hpos : 0 < (p:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hpn)
  have hi := three_marks_degree c hc P (show 1 ≤ j-3 by omega) hz hr wh hb ht hd
  have hc' : (∑ b ∈ range (j-3), (j-3) / p^(3*b)) =
      chainCount (p^3) (j-3) (j-4+1) := by
    rw [chainCount_eq, show j-4+1 = j-3 by omega]
    simp only [pow_mul]
  rw [hc'] at hi
  refine ⟨m, N, j-4, hm, hm', hl, ?_⟩
  have hL := mul_le_mul_of_nonneg_left (from_nat hi) hs.le
  have hD₀ := mul_le_mul_of_nonneg_left h₀
    (show 0 ≤ (chainCount (p^3) (j-3) (j-4+1):ℝ) by positivity)
  have hD₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ((j-3:ℕ):ℝ) by positivity)
  have hW := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ (((j-3)/p^3:ℕ):ℝ)*p / (p-1) by positivity)
  linarith only [hu, hL, hD₀, hD₁, hW]
/-- Prescribed-point tolerances for `p ≥ n+1`. -/
theorem Charts.target_large (hc : IndependentMarks p c) (he : 0 < ε) (hs : ε < 1/100)
    (hp : 3 ≤ p) (hl : n+1 ≤ p)
    (h : Initial d n (2*ε) (6*(p:ℝ)/(p-1)))
    (e : Charts c d n (2*ε) (8*ε)) :
    4 + exp (1 / (40*ε)) ≤ (n:ℝ)+1 :=
  ABCHeight.Length.target_large he hs hp hl h (e.three hc)

/-- Counting tolerances at all three points for `p ≥ n+1`. -/
theorem Charts.count_large (hc : IndependentMarks p c) (he : 0 < ε) (hs : ε < 1/100)
    (hp : 3 ≤ p) (hl : n+1 ≤ p)
    (h : Initial d n (ε/2) (6*(p:ℝ)/(p-1)))
    (e : Charts c d n (ε/2) (4*ε)) :
    4 + 5/3 * exp (1 / (14*ε)) ≤ (n:ℝ)+1 :=
  ABCHeight.Length.count_large he hs hp hl h (e.three hc)

/-- Prescribed-point tolerances for all `p ≥ 3`. -/
theorem Charts.target_all (hc : IndependentMarks p c) (he : 0 < ε) (hs : ε < 1/100) (hp : 3 ≤ p)
    (h : Initial d n (2*ε) (6*(p:ℝ)/(p-1)))
    (e : Charts c d n (2*ε) (8*ε)) :
    4 + 1/2 * exp (117 / (4760*ε)) ≤ (n:ℝ)+1 :=
  ABCHeight.Length.target_all he hs hp h (e.three hc)

/-- Counting tolerances at all three points for all `p ≥ 3`. -/
theorem Charts.count_all (hc : IndependentMarks p c) (he : 0 < ε) (hs : ε < 1/100) (hp : 3 ≤ p)
    (h : Initial d n (ε/2) (6*(p:ℝ)/(p-1)))
    (e : Charts c d n (ε/2) (4*ε)) :
    4 + exp (117 / (1658*ε)) ≤ (n:ℝ)+1 :=
  ABCHeight.Length.count_all he hs hp h (e.three hc)

end
end ABCHeight.Length
