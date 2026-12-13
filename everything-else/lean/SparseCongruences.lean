import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
Scalar part of the proof for sparse congruences, including the
integer correction to the discriminant estimate and the exponent
for approximation to the square root of the cofactor.
-/
namespace SparseCongruences

/-- A tangent inequality valid on all integer layers. -/
theorem integer_layer (b r : ℤ) :
    2*r*b - r*(r+1) ≤ b*(b-1) := by
  rcases le_or_gt b r with h|h
  · have H : 0 ≤ (r-b)*(r-b+1) := mul_nonneg (by omega) (by omega)
    linarith
  · have H : 0 ≤ (b-r)*(b-r-1) := mul_nonneg (by omega) (by omega)
    linarith

/-- For the integral degree N, use the layer tangent at r.
The dependence on N disappears because 3r > N is strict. -/
theorem algebraic_bound {N r : ℕ} {w q : ℝ}
    (hn : 0 < N) (hs : 3*N ≤ 8*r) (hq : q ≤ 8)
    (hd : 2*r*(N:ℝ)*w - q*r*(r+1:ℝ) ≤ 16*r*(N-2*r:ℝ)) :
    w ≤ 4 := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hi : (N:ℝ) + 1 ≤ 3*r := by
    exact_mod_cast (show N+1 ≤ 3*r by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*r*N by positivity)
  have h1 := mul_le_mul_of_nonneg_right hq
    (show (0:ℝ) ≤ r*(r+1:ℝ) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hi hr.le
  linarith

/-- Scalar bound after Cauchy-Schwarz, with 29 included. -/
theorem free_bound {s w q : ℝ} (hs : 6 ≤ s)
    (hq : q ≤ 8) (hp : 0 ≤ q)
    (h : 8*w^2 ≤ s*(8-s)*q) :
    w^2 ≤ 12 := by
  have hv : s*(8-s) ≤ 12 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hv hp,hq,h]

/-- At w=4 all sharp algebraic cases have very small degree. -/
theorem equality_cases {N r : ℕ} {w q : ℝ}
    (hn : 0 < N) (hs : 3*N ≤ 8*r) (hc : 2*r ≤ N)
    (hq : q ≤ 8)
    (hd : 2*r*(N:ℝ)*w - q*r*(r+1:ℝ) ≤ 16*r*(N-2*r:ℝ))
    (hw : 4 ≤ w) :
    w = 4 ∧ q = 8 ∧
        ((N = 2 ∧ r = 1) ∨ (N = 5 ∧ r = 2) ∨ (N = 8 ∧ r = 3)) := by
  have he := le_antisymm (algebraic_bound hn hs hq hd) hw
  refine ⟨he,?_⟩
  rw [he] at hd
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hz : (8-q)*((r:ℝ)+1) + 8*(3*r-(N:ℝ)-1) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hd]
  have hi : (N:ℝ)+1 ≤ 3*r := by exact_mod_cast (show N+1 ≤ 3*r by omega)
  have ht : q = 8 := by
    by_contra! h
    linarith only [hz,hi,mul_pos (sub_pos.mpr (lt_of_le_of_ne hq h))
        (show (0:ℝ) < r+1 by linarith)]
  rw [ht] at hz
  have hj : (3:ℝ)*r = N+1 := by linarith
  have hk : 3*r = N+1 := by exact_mod_cast hj
  exact ⟨ht,by omega⟩

/-- Translating the local bound for p into the gap at sqrt(m),
where a = 8-s is its size in units of log P. -/
theorem gap_at_square_root {s a saving distance : ℝ}
    (ha : a = 8-s) (he : saving ≤ s*(1-s/8))
    (hd : a ≤ saving + distance) : a^2 ≤ 8*distance := by
  rw [ha] at hd ⊢
  linarith

/-- Even a near extremum forces one of three possible degree pairs. -/
theorem near_extreme {N r : ℕ} {w q : ℝ}
    (hn : 0 < N) (hs : 3*N ≤ 8*r) (hc : 2*r ≤ N)
    (hq : q ≤ 8)
    (hd : 2*r*(N:ℝ)*w - q*r*(r+1:ℝ) ≤ 16*r*(N-2*r:ℝ))
    (hw : 15 < 4*w) :
    (N = 2 ∧ r = 1) ∨ (N = 5 ∧ r = 2) ∨ (N = 8 ∧ r = 3) := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have he : (48:ℝ)*r < 17*N+16 := by
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [hd, mul_le_mul_of_nonneg_right hq
      (show (0:ℝ) ≤ r*(r+1:ℝ) by positivity),
      mul_lt_mul_of_pos_left hw (mul_pos hn' hr)]
  have he' : 48*r < 17*N+16 := by exact_mod_cast he
  have hsmall : N < 16 := by omega
  have hstep : 3*r = N+1 := by omega
  omega

end SparseCongruences

#print axioms SparseCongruences.integer_layer
#print axioms SparseCongruences.algebraic_bound
#print axioms SparseCongruences.free_bound
#print axioms SparseCongruences.equality_cases
#print axioms SparseCongruences.gap_at_square_root
#print axioms SparseCongruences.near_extreme
