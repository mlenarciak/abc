import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Finite algebraic and numerical parts of the Pell class-order estimate.
The prime-selection lemma, interpolation and logarithm lattice lower bound
are proved in the accompanying paper. Here we verify the local constants,
the determinant inequality and the consequences for the square divisor.
-/

namespace BenchmarkClassOrder

theorem norm_identities {u v : ℝ} (h : u ^ 2 - v ^ 2 = -1) :
    (1 + u + v) * (1 + u - v) = 2 * u ∧
    (1 - u - v) * (1 - u + v) = -2 * u ∧
    (u + v) * (u - v) = -1 := by
  constructor
  · linarith
  constructor <;> linarith

theorem fourier_cost {p : ℝ} (hp : 2 ≤ p) :
    2 / (p - 1) + (p - 2) / (p - 1) ^ 2 ≤ 3 / (p - 1) := by
  have hp' : 0 < p - 1 := by linarith
  field_simp
  linarith

theorem fourier_decay {p : ℝ} (hp : 11 ≤ p) :
    3 / (p - 1) ≤ 1 / Real.sqrt p := by
  have hp' : 0 < p - 1 := by linarith
  have h0 : 0 < p := by linarith
  rw [div_le_div_iff₀ hp' (Real.sqrt_pos.mpr h0)]
  have hs : (3 * Real.sqrt p) ^ 2 ≤ (p - 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h0.le]
    nlinarith
  nlinarith [Real.sqrt_nonneg p]

theorem determinant_gap {r d L C q E : ℝ}
    (hd : 0 < d) (hq : 0 < q) (hC : 0 < C)
    (hr : 16 * d * L < r) (hE : 4 * d * E ≤ (r - 16 * d * L) * C) :
    8 * L * q * C + E * q < r * q * C / (2 * d) := by
  rw [lt_div_iff₀ (by positivity)]
  have h1 := mul_lt_mul_of_pos_right hr (by positivity : 0 < q * C)
  have h2 := mul_le_mul_of_nonneg_right hE hq.le
  linarith

theorem class_order_linear {n c H R L : ℝ}
    (hn : 0 < n) (hc : 0 ≤ c) (hH : 0 ≤ H)
    (hR : R ≤ L * n) (hb : n ^ 2 ≤ c * H * R) :
    n ≤ c * L * H := by
  apply le_of_mul_le_mul_right _ hn
  linarith [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ c * H)]

theorem log_bound {n D c : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hc : 1 ≤ c)
    (h : n ^ 2 ≤ c * Real.sqrt D * Real.log (2 * D)) :
    n ^ 2 ≤ 4 * c * Real.sqrt D * Real.log (2 * n) := by
  have hn0 : 0 < n := by linarith
  have hD0 : 0 < D := by linarith
  have hc0 : 0 < c := by linarith
  have hl : 1 / 2 ≤ Real.log (2 * n) := by
    have hu := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : 2 ≤ 2 * n)
    linarith [Real.log_two_gt_d9]
  by_cases hd : n ^ 4 ≤ D
  · have hs : n ^ 2 ≤ Real.sqrt D := by
      apply (Real.le_sqrt (by positivity) hD0.le).mpr
      convert hd using 1
      ring
    have ht := mul_le_mul hc hl (by norm_num) hc0.le
    have hw := mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg D)
    linarith [Real.sqrt_nonneg D]
  · have hv : 2 * D ≤ (2 * n) ^ 4 := by linarith
    have ht := Real.log_le_log (by positivity : 0 < 2 * D) hv
    rw [Real.log_pow] at ht
    norm_num at ht
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ c * Real.sqrt D)]

theorem fourth_power {n D c : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hc : 1 ≤ c)
    (h : n ^ 2 ≤ c * Real.sqrt D * Real.log (2 * D)) :
    n ^ 4 ≤ 16 * c ^ 2 * D * (Real.log (2 * n)) ^ 2 := by
  have hs := pow_le_pow_left₀ (sq_nonneg n) (log_bound hn hD hc h) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ D)] at hs
  linarith

theorem square_divisor {n D c g U : ℝ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hc : 1 ≤ c)
    (hg : 0 ≤ g) (hU : 1 ≤ U) (hu : D * g ^ 2 ≤ U ^ 2 + 1)
    (h : n ^ 2 ≤ c * Real.sqrt D * Real.log (2 * D)) :
    g * n ^ 2 ≤ 8 * c * U * Real.log (2 * n) := by
  have hs : (Real.sqrt D * g) ^ 2 ≤ (2 * U) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ D)]
    nlinarith
  have ht : Real.sqrt D * g ≤ 2 * U := by nlinarith
  have hlog := Real.log_nonneg (by linarith : 1 ≤ 2 * n)
  have hc0 : 0 ≤ c := by linarith
  linarith [mul_le_mul_of_nonneg_left (log_bound hn hD hc h) hg,
    mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 4 * c * Real.log (2 * n))]

end BenchmarkClassOrder
