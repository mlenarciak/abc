import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Finset

/-!
Finite matrix and numerical steps of weighted-jets-and-orders.tex.
The existence of a nonzero minor by interpolation and the analytic
truncation bound are hypotheses in the applications of these transfers.
-/
namespace LinearCoefficientBound

/-- Adding lower derivative orders to each derivative row preserves
the determinant, after indexing in increasing order of derivatives. -/
theorem derivative_row_change {K : Type*} [Field K] (n : ℕ)
    (A T B : Matrix (Fin n) (Fin n) K)
    (hT : ∀ i j, i < j → T i j = 0)
    (hD : ∀ i, T i i = 1)
    (hB : ∀ i j, B i j = ∑ k, T i k * A k j) :
    B.det = A.det := by
  have h : B = T * A := by ext i j; rw [Matrix.mul_apply, hB]
  rw [h, Matrix.det_mul, Matrix.det_of_lowerTriangular]
  · simp [hD]
  · intro i j hij
    exact hT i j hij

/-- Expand c^γ times the coefficient of a polynomial P(Y) times the
truncated exponential. Group the resulting terms by the sum of the
indices of Y. Each contributes only one vector per exponent γ. -/
theorem combined_rank {I C G K : Type*} [Field K] [Fintype C] [Fintype G]
    (d r : ℕ)
    (a : I → G → Fin (d+r) → K)
    (u : G → C → K) (P : Fin (d+1) → C → K) (E : Fin r → C → K)
    (ix : Fin (d+1) → Fin r → Fin (d+r))
    (M : Matrix I C K)
    (hM : ∀ i c, M i c = ∑ g, ∑ j, ∑ b,
        a i g (ix j b) * (u g c * (P j c * E b c))) :
    M.rank ≤ Fintype.card G * (d+r) := by
  let A : Matrix I (G × Fin (d+r)) K := fun i z => a i z.1 z.2
  let B : Matrix (G × Fin (d+r)) C K := fun z c =>
     ∑ j, ∑ b, if ix j b = z.2 then u z.1 c * (P j c * E b c) else 0
  have h : M = A * B := by
    ext i c
    rw [hM, Matrix.mul_apply,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    simp only [A, B, Finset.mul_sum,mul_ite,mul_zero]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_ite_eq]
  rw [h]
  refine (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin]

/-- Index of the combined coefficient of a polynomial of degree ≤d
and a truncated exponential of degree <r. -/
def combined_index (d r : ℕ) (j : Fin (d+1)) (b : Fin r) : Fin (d+r) :=
  ⟨j.val+b.val, Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ j.isLt) b.isLt⟩

/-- If the deep and low coefficient counts satisfy the indicated bounds,
the combined truncation has fewer than half the rows. The constant 2
majorizes exp(1/32). -/
theorem rank_limit (n k L m : ℝ) (hk : 1 ≤ k) (hm : 0 < m)
    (hn : n ≤ k) (hn' : 0 ≤ n) (hL : (2:ℝ)^20*k^2*L ≤ m) :
    2*(n+1)*(L+m/(32*k)) < m/2 := by
  have hp : 0 < k := by linarith
  have ha : L ≤ m/(32*k) := by
    apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) hp)).mpr
    by_cases h : 0 ≤ L
    · have hsmall : 32*k ≤ (2:ℝ)^20*k^2 := by nlinarith
      nlinarith only [hL,mul_le_mul_of_nonneg_right hsmall h]
    · have hsmall := mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge h) (show (0:ℝ) ≤ 32*k by linarith)
      linarith
  have hnn : 0 ≤ 2*(n+1) := by linarith
  calc
    _ ≤ 2*(n+1)*(m/(32*k)+m/(32*k)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left ha _) hnn
    _ < m/2 := by
      rw [← add_div,← mul_div_assoc]
      apply (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) hp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hn hm.le,
        mul_le_mul_of_nonneg_right hk hm.le, hm]

/-- At the two truncation boundaries, either omitted coordinate
supplies the full local order. -/
theorem omitted_order (m k e d b t v : ℕ)
    (ht : m*d ≤ 32*k*b ∨ d ≤ 32*k*t)
    (hv : e*(b+m*t) ≤ 4*v) : e*m*d ≤ 128*k*v := by
  have h : m*d ≤ 32*k*(b+m*t) := by
    rcases ht with hb | hc
    · exact hb.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    · have h' := Nat.mul_le_mul_left m hc
      nlinarith only [h', Nat.zero_le (k*b)]
  nlinarith only [Nat.mul_le_mul_left e h,Nat.mul_le_mul_left (32*k) hv]

/-- Enough additional additive degree to pay for the m product centers. -/
theorem volume_criterion (k m L V : ℝ)
    (hm : 0 < m) (hL : 0 ≤ L)
    (ha : m ≤ 2^21*k^2*L)
    (hV : 2^25*k^2 ≤ V) : 12*m ≤ L*V := by
  nlinarith only [hm,ha,mul_le_mul_of_nonneg_left hV hL]

/-- Comparison of the final logarithmic cost, including the additive
polynomial, with the local gain. -/
theorem terminal_comparison (P m k J : ℝ) (hp : 0 < P) (hm : 0 < m)
    (hJ : 1024*k*J ≤ m*P)
    (hpf : m*P ≤ m*P/4 + m*P/8 + 512*k*J) : False := by
  linarith only [hJ,hpf,mul_pos hm hp]

end LinearCoefficientBound

#print axioms LinearCoefficientBound.derivative_row_change
#print axioms LinearCoefficientBound.combined_rank
#print axioms LinearCoefficientBound.rank_limit
#print axioms LinearCoefficientBound.omitted_order
#print axioms LinearCoefficientBound.volume_criterion
#print axioms LinearCoefficientBound.terminal_comparison
