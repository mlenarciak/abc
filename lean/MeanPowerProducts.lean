import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Finset

/-!
Finite transfers for the mean estimate. Matrix nonvanishing via geometry
and the analytic expansions at each prime remain written mathematics.
-/
namespace MeanPowerProducts

/-- Every target index admits a source in the preceding range. -/
theorem source_target {p Y t : ℕ} (h : 2 ≤ p) (hp : p ≤ Y)
    (ht : Y ≤ t) (ht' : t < 2*Y) :
    t-p < t ∧ t-p < 2*Y ∧ t = t-p + p := by omega

/-- At a place maximizing the first coordinate, even a center that
participates in both roles can be used without creating a cycle. -/
theorem precedes {t p z w : ℝ} (hp : 1 < p)
    (hz : 0 < z) (hw : w ≤ z) :
    (t-p)*z + w < t*z := by
  nlinarith only [hw, mul_pos (sub_pos.mpr hp) hz]

/-- Subtracting source rows in every target row simultaneously,
with the sources ordered before the targets, preserves the determinant. -/
theorem source_row_subtraction {K : Type*} [Field K] (n : ℕ)
    (A T B : Matrix (Fin n) (Fin n) K)
    (hT : ∀ i j, i ≤ j → T i j = 0)
    (hB : B = A - T * A) : B.det = A.det := by
  have he : B = (1-T)*A := by rw [sub_mul,one_mul,hB]
  rw [he, Matrix.det_mul, Matrix.det_of_lowerTriangular]
  · simp [hT]
  · intro i j hij
    change i < j at hij
    rw [Matrix.sub_apply,Matrix.one_apply_ne hij.ne,hT i j hij.le,sub_zero]

/-- Every retained low term is in the source space. -/
theorem source_weight {d θ μ b ν j : ℕ}
    (h : b+ν < d-(θ+μ)) (hj : j ≤ μ+ν) :
    θ+b+j < d := by omega

/-- The ceiling and factorial estimates for one multiplicative
variable. Here w is the order of the logarithm and f the factorial loss. -/
theorem coordinate_order {a w ν f : ℕ} (ha : 1 ≤ a)
    (hw : 3*a ≤ 4*w) (hf : 2*f ≤ ν) :
    a*ν + 2*f ≤ 2*(w*ν) := by
  have hh : a+1 ≤ 2*w := by omega
  nlinarith only [hf, Nat.mul_le_mul_right ν hh]

/-- An omitted term has order at least half the residual weight.
The variables are the additive increment b, the weighted orders μ, ν,
the aggregate factorial loss f and the logarithmic contribution q. -/
theorem omitted_order {ι : Type*} [Fintype ι]
    {d θ μ b v : ℕ} (ν f q : ι → ℕ)
    (h : d-(θ+μ) ≤ b+∑ j, ν j)
    (hf : ∀ j, ν j + 2*f j ≤ 2*q j)
    (hv : b + ∑ j, q j ≤ v + ∑ j, f j) :
    d-(θ+μ) ≤ 2*v := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  omega

/-- Multiplication by one coordinate in the integer-valued basis. -/
theorem one_power (x j : ℕ) :
    x * x.choose j = j * x.choose j + (j+1) * x.choose (j+1) := by
  have h := Nat.add_one_mul_choose_eq x j
  rw [Nat.choose_succ_succ'] at h
  nlinarith only [h]

/-- The sum of the indices and the number of translations determine
the toric component of a product of centers. -/
theorem product_index {ι G : Type*} [Fintype ι] [CommMonoid G]
    (z w : G) (t i : ι → ℕ) :
    (∏ j, z ^ t j * w ^ i j) = z ^ (∑ j, t j) * w ^ (∑ j, i j) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]

/-- At most 2bY(b+1) different pairs of parameters for b-fold products. -/
theorem product_count {Y b : ℕ} (hb : 0 < b) (t i : Fin b → ℕ)
    (ht : ∀ j, t j < 2 * Y) (hi : ∀ j, i j ≤ 1) :
    (∑ j, t j) < 2*b*Y ∧ (∑ j, i j) ≤ b := by
  constructor
  · have h := Finset.sum_lt_sum_of_nonempty
      (s := Finset.univ) ⟨⟨0,hb⟩, Finset.mem_univ _⟩ (fun j _ => ht j)
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)

/-- Power cancellation in the optimized choice of L, theta.
S stands for log(e*T) and t for T. -/
theorem column_volume (k : ℕ) (Y ρ L S t : ℝ)
    (ht : 0 ≤ t) (hp : 0 ≤ ρ) (hs : 0 < S)
    (hL : Y * ρ ≤ L * S) (hr : ρ^(k+1) * t = S) :
    Y ≤ L * ρ^k * t := by
  apply le_of_mul_le_mul_right _ hs
  calc
    Y * S = Y * ρ * (ρ^k * t) := by rw [← hr,pow_succ]; ring
    _ ≤ L * S * (ρ^k * t) :=
      mul_le_mul_of_nonneg_right hL (mul_nonneg (pow_nonneg hp _) ht)
    _ = _ := by ring

/-- Contribution of the paired fraction of the rows after taking the
weighted simplex centroid. -/
theorem local_gain (n x : ℝ) (hn : 0 ≤ n) (hx : 1/4 ≤ x) :
    1/(8*(n+2)) ≤ x/(2*(n+2)) := by
  have hp : 0 < n+2 := by linarith
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hp) (mul_pos (by norm_num) hp)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hx hp.le]

end MeanPowerProducts

#print axioms MeanPowerProducts.source_target
#print axioms MeanPowerProducts.precedes
#print axioms MeanPowerProducts.source_row_subtraction
#print axioms MeanPowerProducts.source_weight
#print axioms MeanPowerProducts.coordinate_order
#print axioms MeanPowerProducts.omitted_order
#print axioms MeanPowerProducts.one_power
#print axioms MeanPowerProducts.product_index
#print axioms MeanPowerProducts.product_count
#print axioms MeanPowerProducts.column_volume
#print axioms MeanPowerProducts.local_gain
