import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Numerical and group-theoretic steps for first-occurrence primes on odd quartic multiples. -/

namespace OddQuarticMultiples

/-- The unreduced coordinates in the duplication formula have height between
one half and eight times the fourth power of the input height. -/
theorem raw_doubling_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max a b) ^ 4 / 2 ≤ max ((a ^ 2 - b ^ 2) ^ 2) (4 * a * b * (a ^ 2 + b ^ 2)) ∧
      max ((a ^ 2 - b ^ 2) ^ 2) (4 * a * b * (a ^ 2 + b ^ 2)) ≤ 8 * (max a b) ^ 4 := by
  let M := max a b
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := le_max_right _ _
  have hM : 0 ≤ M := ha.trans haM
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hquad : 0 ≤ 2 * a ^ 2 - a * b + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]
  have hmix := mul_nonneg hab hquad
  have hleft := le_max_left ((a ^ 2 - b ^ 2) ^ 2) (4 * a * b * (a ^ 2 + b ^ 2))
  have hright := le_max_right ((a ^ 2 - b ^ 2) ^ 2) (4 * a * b * (a ^ 2 + b ^ 2))
  constructor
  · rcases le_total a b with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (a ^ 2)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (b ^ 2)]
  · change max _ _ ≤ 8 * M ^ 4
    apply max_le
    · have ha4 : a ^ 4 ≤ M ^ 4 := by gcongr
      have hb4 : b ^ 4 ≤ M ^ 4 := by gcongr
      nlinarith [sq_nonneg (a * b), sq_nonneg (M ^ 2)]
    · calc
        4 * a * b * (a ^ 2 + b ^ 2) ≤ 4 * M * M * (M ^ 2 + M ^ 2) := by gcongr
        _ = 8 * M ^ 4 := by ring

/-- A quantitative positive margin after subtracting the finite logarithmic error. -/
theorem log_mass_margin {n J height err : ℝ} (hn : 3 ≤ n) (hJ : n ^ 2 / 2 ≤ J)
    (hh : 1 ≤ height) (he : err ≤ 4 / 3 * n + Real.log n) :
    3 ≤ 2 * J * height - err := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < n by linarith)
  have hJ0 : 0 ≤ J := by nlinarith [sq_nonneg n]
  nlinarith [mul_nonneg hJ0 (sub_nonneg.mpr hh),
    mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ n + 2 / 3 by linarith)]

/-- The Hasse upper bound yields a lower bound for a first-occurrence prime. -/
theorem hasse_lower_bound {n q : ℝ} (hn : 1 ≤ n) (hq : 0 ≤ q)
    (h : 4 * n ≤ (Real.sqrt q + 1) ^ 2) : (2 * Real.sqrt n - 1) ^ 2 ≤ q := by
  have hn' := Real.sq_sqrt (show 0 ≤ n by linarith)
  have hq' := Real.sq_sqrt hq
  have h1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have h2 : 2 * Real.sqrt n ≤ Real.sqrt q + 1 := by
    by_contra! hlt
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (show 0 < 2 * Real.sqrt n + (Real.sqrt q + 1) by linarith [Real.sqrt_nonneg q])]
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt q - (2 * Real.sqrt n - 1) by linarith)
    (show 0 ≤ Real.sqrt q + (2 * Real.sqrt n - 1) by linarith [Real.sqrt_nonneg q])]

/-- An odd multiple of a point with double zero preserves the point, which
prevents it from also arising through a multiple in the indicated subgroup. -/
theorem odd_multiple_outside {G : Type*} [AddCommGroup G] (C : AddSubgroup G)
    {P T : G} {m n : ℕ} (hm : m • P = T) (hn : Odd n) (hT : 2 • T = 0)
    (hout : T ∉ C) : n • P ∉ C := by
  intro hmem
  obtain ⟨k, hk⟩ := hn
  have hfix : n • T = T := by
    rw [hk, add_nsmul, mul_nsmul, hT]
    simp
  have heq : m • (n • P) = T := by rw [smul_comm m n, hm, hfix]
  exact hout (heq ▸ C.nsmul_mem hmem m)

/-- The seed slope 5/1 and an explicit later slope have the same squarefree
kernel 626; the displayed later square part has the prime divisor 193. -/
theorem seed_626 : (5 : ℕ) ^ 4 + 1 = 626 ∧
    (241795 : ℕ) ^ 4 + 146953 ^ 4 = 626 * 2491034209 ^ 2 ∧
    (193 : ℕ).Prime ∧ 193 ∣ (2491034209 : ℕ) := by
  norm_num

#print axioms raw_doubling_bounds
#print axioms log_mass_margin
#print axioms hasse_lower_bound
#print axioms odd_multiple_outside
#print axioms seed_626

end OddQuarticMultiples
