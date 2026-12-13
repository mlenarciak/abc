import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Selected finite steps of the sparse-relation power saving.
The compression identity, common-factor removal, coefficient inequality
and the final scalar comparisons are independent of the analytic inputs.
-/

namespace SparsePowerSaving

theorem compression_error (n h t v w a : ℤ)
    (hn : n = h * t + v) :
    h * (w - t * a) - v * a = h * w - n * a := by
  rw [hn]
  ring

theorem compression_evaluation {R : Type*} [CommMonoid R] (q : R)
    (a t b : ℕ) :
    q ^ b * (q ^ t) ^ a = q ^ (b + t * a) := by
  rw [pow_add, pow_mul]

theorem quotient_binomial (z m : ℕ) :
    (z + m).choose z ≤ 2 ^ (z + m) :=
  Nat.choose_le_two_pow _ _

section RemoveCommon
variable {R : Type*} [CommRing R] [IsDomain R]

theorem common_factor_low {F p A B : R} {i j : ℕ} (hF : F ≠ 0)
    (h : F ^ i * A + p * (F ^ j * B) = 0) (hij : i ≤ j) :
    p ∣ A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add] at h
  refine ⟨-(F ^ k * B), ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero i hF)
  rw [mul_neg, mul_neg, ← add_eq_zero_iff_eq_neg]
  convert h using 1
  ring

theorem common_factor_high {F p m A B : R} {i j : ℕ}
    (hF : F ≠ 0) (hFp : F = p ^ 2 * m)
    (h : F ^ i * A + p * (F ^ j * B) = 0) (hji : j < i) :
    p ∣ B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
  have hp : p ≠ 0 := by
    intro he
    simp [he] at hFp
    exact hF hFp
  rw [pow_add, pow_succ] at h
  refine ⟨-(m * F ^ k * A), ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hp (pow_ne_zero j hF))
  rw [mul_neg, mul_neg, ← add_eq_zero_iff_eq_neg]
  rw [hFp] at h ⊢
  convert h using 1
  ring

theorem common_factor {F p m A B : R} {i j : ℕ}
    (hF : F ≠ 0) (hFp : F = p ^ 2 * m)
    (h : F ^ i * A + p * (F ^ j * B) = 0) :
    p ∣ A ∨ p ∣ B := by
  rcases le_or_gt i j with hij | hji
  · exact Or.inl (common_factor_low hF h hij)
  · exact Or.inr (common_factor_high hF hFp h hji)

/-- Factor the two signed sums separately. A common exponent compression
is unnecessary provided both distinguished polynomials evaluate to F. -/
theorem divisor_or_complement {F D E A B : R} {i j : ℕ}
    (hF : F ≠ 0) (hd : F = D * E)
    (h : F ^ i * A + D * (F ^ j * B) = 0) :
    D ∣ A ∨ E ∣ B := by
  rcases le_or_gt i j with hij | hji
  · exact Or.inl (common_factor_low hF h hij)
  right
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
  have hn : D ≠ 0 := by
    intro he
    apply hF
    rw [hd, he, zero_mul]
  rw [pow_add, pow_succ] at h
  refine ⟨-(F ^ k * A), ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero j hF))
  rw [mul_neg, mul_neg, ← add_eq_zero_iff_eq_neg]
  rw [hd] at h ⊢
  convert h using 1
  ring

end RemoveCommon

theorem saving {H h L D c E T A : ℝ}
    (hh : h ≤ T) (hL : 0 ≤ L) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hD : D ≤ A * h) (hE : h * E ≤ 2 * T)
    (hR : H ≤ 2 * h * L + D * c + 4 * h * E) :
    H ≤ (8 + 2 * L + A * c) * T := by
  have hDT := le_trans hD (mul_le_mul_of_nonneg_left hh hA)
  linarith only [mul_le_mul_of_nonneg_right hh hL,
    mul_le_mul_of_nonneg_right hDT hc, hE, hR]

theorem bootstrap_width {H W n T A B c : ℝ} (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hT : 1 ≤ T) (hH : H ≤ B * T)
    (hW : W ≤ A * (H + c)) (hn : A * (B + c) * T ≤ n) :
    W ≤ n := by
  have he : H + c ≤ (B + c) * T := by
    linarith only [hH, mul_le_mul_of_nonneg_left hT hc]
  have ha := mul_le_mul_of_nonneg_left he hA
  linarith only [hW, ha, hn]

theorem two_signed_terms {H W K : ℝ} (hK : 1 ≤ K)
    (hH : H ^ 2 ≤ 16 * W) (hW : W ≤ K * (H + 1)) :
    H ≤ 32 * K := by
  by_contra! h
  have h1 : 0 < H := by linarith
  have h2 : H ^ 2 > 32 * K * H := by
    rw [sq]
    exact mul_lt_mul_of_pos_right h h1
  have hh : 1 ≤ H := by linarith
  linarith only [hH, hW, h2, mul_le_mul_of_nonneg_left hh (show 0 ≤ K by linarith)]

/-- Comparison with the optimized height bound, writing T for
the compression radius to the power L-1 and U for n over that radius. -/
theorem uniform_bound {H T U L A : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    (hA : A ≤ 24 * L) (hTU : L ^ 2 * T = U)
    (hR : H ≤ A * T + 4 * U) :
    H ≤ (4 + 24 / L) * U := by
  have h : H ≤ (24 * L) * T + 4 * U :=
    le_trans hR (add_le_add_left (mul_le_mul_of_nonneg_right hA hT) _)
  have he : (24 * L) * T + 4 * U = (4 + 24 / L) * U := by
    rw [← hTU, add_mul, div_mul_eq_mul_div]
    have hn : L ≠ 0 := ne_of_gt hL
    rw [add_comm, add_right_inj, eq_div_iff hn]
    ring
  exact h.trans_eq he

/-- Terminal table for a quotient of two signed sums of length at most two.
The first exponent can be reduced to six and the second to two.
The row index for F can then be reduced modulo the first exponent. -/
def short_divisors_checked : Bool :=
  [(1, 0), (2, 0), (3, 1), (4, 1), (6, 2)].all fun (a, b) =>
    [29^a - 1, 29^a + 1].all fun u =>
      (if b = 0 then [1, 2] else [29^b - 1, 29^b + 1]).all fun v =>
        u % v != 0 || (List.range a).all fun j =>
          (1 + 169 * 29^(2*j)) % (u / v) != 0

theorem two_term_divisor_table : short_divisors_checked = true := by
  decide +kernel

theorem exponent_cases {a b : ℕ} (ha : 1 ≤ a)
    (h : a ≤ 2 * b + 2) (hb : b = 0 ∨ 3 * b ≤ a) :
    (a, b) ∈ ([(1, 0), (2, 0), (3, 1), (4, 1), (6, 2)] : List (ℕ × ℕ)) := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

end SparsePowerSaving

#print axioms SparsePowerSaving.compression_error
#print axioms SparsePowerSaving.compression_evaluation
#print axioms SparsePowerSaving.quotient_binomial
#print axioms SparsePowerSaving.common_factor_low
#print axioms SparsePowerSaving.common_factor_high
#print axioms SparsePowerSaving.common_factor
#print axioms SparsePowerSaving.divisor_or_complement
#print axioms SparsePowerSaving.saving
#print axioms SparsePowerSaving.bootstrap_width
#print axioms SparsePowerSaving.two_signed_terms
#print axioms SparsePowerSaving.uniform_bound
#print axioms SparsePowerSaving.two_term_divisor_table
#print axioms SparsePowerSaving.exponent_cases
