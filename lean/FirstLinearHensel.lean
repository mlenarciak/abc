import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! An integer seed in the 11-adic branch of the third linear mark, at every prescribed depth. -/

namespace FirstLinearHensel
open Polynomial
noncomputable section

/-- Signed coordinates of the third slope on the affine chart with denominator one. -/
def numerator : ℤ[X] := X * (X ^ 8 - 6 * X ^ 4 - 3)
def denominator : ℤ[X] := 3 * X ^ 8 + 6 * X ^ 4 - 1
def hit : ℤ[X] := numerator + denominator

/-- Initial linear and quartic factors and the three other linear factors at index three. -/
def otherFactors : ℤ[X] :=
  X * (X ^ 2 - 1) * (X ^ 4 + 1) * numerator * denominator * (numerator - denominator)

private theorem values_at_two : hit.eval 2 = 1177 ∧ hit.derivative.eval 2 = 5085 := by
  norm_num [hit, numerator, denominator, derivative_mul, derivative_X_pow]

private theorem lift_to_power (c : ℤ) (hc : 11 ∣ c) (j : ℕ) :
    ∃ t : ℤ, 6 ∣ t - 1 ∧ 11 ∣ t - 2 ∧ 11 ^ j ∣ hit.eval t - c := by
  induction j with
  | zero => exact ⟨13, by decide, by decide, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht6, ht11, hj⟩ := ih
    let h := hit.eval t - c
    have h11 : 11 ∣ h := by
      have hd := ht11.trans (sub_dvd_eval_sub t 2 hit)
      rw [values_at_two.1] at hd
      dsimp [h]
      omega
    have hd := ht11.trans (sub_dvd_eval_sub t 2 hit.derivative)
    rw [values_at_two.2] at hd
    have hz : 11 ∣ 1 - 48 * hit.derivative.eval t := by omega
    obtain ⟨k, hk⟩ := hit.binomExpansion t (-48 * h)
    refine ⟨t + -48 * h, by omega, by omega, ?_⟩
    have hcoef : 11 ∣ (1 - 48 * hit.derivative.eval t) + 2304 * k * h :=
      dvd_add hz (dvd_mul_of_dvd_right h11 _)
    rw [pow_succ]
    rw [show hit.eval (t + -48 * h) - c = (hit.eval t - c) *
        (1 - 48 * hit.derivative.eval t + 2304 * k * h) by rw [hk]; dsimp [h]; ring]
    exact mul_dvd_mul hj hcoef

/-- The selected positive representative has exact depth `e` at the sum mark. All other
listed factors are units at 11 and the first residues make `(r,1)` admissible. -/
theorem exact_depth_seed (e : ℕ) (he : 0 < e) :
    ∃ r : ℤ, 1 < r ∧ r < 6 * 11 ^ (e + 1) ∧ r % 6 = 1 ∧ r % 11 = 2 ∧
      11 ^ (e + 1) ∣ hit.eval r - 11 ^ e ∧
      11 ^ e ∣ hit.eval r ∧ ¬11 ^ (e + 1) ∣ hit.eval r ∧ ¬11 ∣ otherFactors.eval r := by
  let M : ℤ := 6 * 11 ^ (e + 1)
  obtain ⟨t, ht6, ht11, ht⟩ := lift_to_power (11 ^ e) (dvd_pow_self 11 he.ne') (e + 1)
  let r := t % M
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by dsimp [M]; positivity)
  have hrM : r < M := Int.emod_lt_of_pos _ (by dsimp [M]; positivity)
  have hdiff : M ∣ r - t := (Int.mod_modEq t M).symm.dvd
  have h6 : (6 : ℤ) ∣ M := dvd_mul_right _ _
  have hp : (11 : ℤ) ^ (e + 1) ∣ M := dvd_mul_left _ _
  have h6' := h6.trans hdiff
  have hp' := hp.trans hdiff
  have h11 := (dvd_pow_self (11 : ℤ) (Nat.succ_ne_zero e)).trans hp'
  have hres : r % 11 = 2 := by omega
  have hr : 11 ^ (e + 1) ∣ hit.eval r - 11 ^ e := by
    have hd := hp'.trans (sub_dvd_eval_sub r t hit)
    rw [show hit.eval r - 11 ^ e = (hit.eval r - hit.eval t) + (hit.eval t - 11 ^ e) by ring]
    exact dvd_add hd ht
  refine ⟨r, by omega, hrM, by omega, hres, hr, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hr
    refine ⟨11 * z + 1, ?_⟩
    rw [pow_succ] at hz
    linear_combination hz
  · intro hn
    have hbad : (11 : ℤ) ^ (e + 1) ∣ 11 ^ e := by
      have hz := dvd_sub hn hr
      rwa [show hit.eval r - (hit.eval r - 11 ^ e) = 11 ^ e by ring] at hz
    have hle := Int.le_of_dvd (show (0 : ℤ) < 11 ^ e by positivity) hbad
    rw [pow_succ] at hle
    linarith [show (0 : ℤ) < 11 ^ e by positivity]
  · intro ho
    have hd := (show 11 ∣ r - 2 by omega).trans (sub_dvd_eval_sub r 2 otherFactors)
    have hb : (11 : ℤ) ∣ otherFactors.eval 2 := by
      have hz := dvd_sub ho hd
      rwa [show otherFactors.eval r - (otherFactors.eval r - otherFactors.eval 2) =
          otherFactors.eval 2 by ring] at hz
    norm_num [otherFactors, numerator, denominator] at hb

/-- Two congruences on cross-products force a height gap between distinct slopes.
The reciprocal saturation constant is `K`: `a₁² ≤ K * 11^e`.  In applications
`e` is the minimum of the two depths and `m²` is the common quartic modulus. -/
theorem saturated_determinant_gap {a₁ b₁ a₂ b₂ m e K : ℕ}
    (hb₁ : b₁ < a₁) (hb₂ : b₂ < a₂) (hne : a₁ * b₂ ≠ a₂ * b₁)
    (hc : Nat.Coprime m 11) (hs : a₁ ^ 2 ≤ K * 11 ^ e)
    (hm : a₁ * b₂ ≡ a₂ * b₁ [MOD m ^ 2]) (hp : a₁ * b₂ ≡ a₂ * b₁ [MOD 11 ^ e]) :
    a₁ * b₂ ≡ a₂ * b₁ [MOD m ^ 2 * 11 ^ e] ∧ a₁ * m ^ 2 < K * a₂ := by
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul ((hc.pow_left 2).pow_right e)).mp ⟨hm, hp⟩
  refine ⟨hboth, ?_⟩
  have h₁ := Nat.mul_lt_mul_of_pos_left hb₂ (show 0 < a₁ by omega)
  have h₂ := Nat.mul_lt_mul_of_pos_right hb₁ (show 0 < a₂ by omega)
  have hsize : m ^ 2 * 11 ^ e < a₁ * a₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hdiv := (Nat.modEq_iff_dvd' h.le).mp hboth
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdiv
      rw [mul_comm a₂ b₁] at *
      omega
    · have hdiv := (Nat.modEq_iff_dvd' h.le).mp hboth.symm
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hdiv
      omega
  have hK : 0 < K := by
    by_contra! hz
    have : K = 0 := by omega
    simp [this] at hs
    omega
  have hmul : a₁ * (a₁ * m ^ 2) < a₁ * (K * a₂) := by
    calc
      a₁ * (a₁ * m ^ 2) = m ^ 2 * a₁ ^ 2 := by ring
      _ ≤ m ^ 2 * (K * 11 ^ e) := Nat.mul_le_mul_left _ hs
      _ = K * (m ^ 2 * 11 ^ e) := by ring
      _ < K * (a₁ * a₂) := Nat.mul_lt_mul_of_pos_left hsize hK
      _ = a₁ * (K * a₂) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- The homogeneous octic on the index-three branch, with its signed middle term. -/
def branchOctic (a b : ℤ) : ℤ :=
  a^8 + 4*a^7*b + 4*a^6*b^2 + 4*a^5*b^3 - 2*a^4*b^4 +
  4*a^3*b^5 + 4*a^2*b^6 + 4*a*b^7 + b^8

theorem branchOctic_division (a b : ℤ) :
    branchOctic a b =
      (a^4 + 4*a^3*b + 4*a^2*b^2 + 4*a*b^3 - 3*b^4) * (a^4+b^4) + 4*b^8 := by
  unfold branchOctic
  ring

/-- At primitive odd positive slopes, the octic and quartic values have gcd exactly two. -/
theorem branchOctic_quartic_gcd {a b : ℕ} (hc : a.Coprime b) (ha : Odd a) (hb : Odd b) :
    Int.gcd (branchOctic a b) ((a : ℤ)^4 + (b : ℤ)^4) = 2 := by
  have cop : b.Coprime (a^4+b^4) :=
    (Nat.coprime_add_iff_left (dvd_pow_self b (by decide : 4 ≠ 0))).2 (hc.symm.pow_right 4)
  have cop8 : Int.gcd ((b : ℤ)^8) ((a : ℤ)^4 + (b : ℤ)^4) = 1 := by
    exact_mod_cast cop.pow_left 8
  rw [branchOctic_division, Int.gcd_mul_right_add_left, Int.gcd_mul_left_left_of_gcd_eq_one cop8]
  have fourth {x : ℕ} (hx : Odd x) : x^4 % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hx
    rw [show (2*k+1)^4 = 4*(4*k^4+8*k^3+6*k^2+2*k)+1 by ring]
    omega
  have hmod : (a^4+b^4) % 4 = 2 := by
    rw [Nat.add_mod, fourth ha, fourth hb]
  have hgcd : Nat.gcd 4 (a^4+b^4) = 2 := by
    rw [Nat.gcd_rec, hmod]
    decide
  exact_mod_cast hgcd

#print axioms branchOctic_division
#print axioms branchOctic_quartic_gcd

/-- The scalar-height comparison for the saturated branch. The local argument
gives zero cost away from 11 and cost at most the scalar for a scalar
divisible by 11. The depth is the logarithm of the 11-power. -/
theorem imprimitive_depth_bound {m : ℕ} {depth l q δ cost : ℝ} (hm : 5 ≤ m)
    (hq : 1 ≤ q) (hheight : (m : ℝ)^2 * q ≤ l + δ)
    (hdepth : depth ≤ 9 * q + δ + cost)
    (hcost : cost = 0 ∨ (11 ≤ m ∧ cost ≤ (m : ℝ))) :
    25 * depth ≤ 9 * l + 34 * δ := by
  have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hnonneg : 0 ≤ (m : ℝ)^2 - 25 := by nlinarith [sq_nonneg ((m : ℝ) - 5)]
  have hpay : 25 * cost ≤ 9 * (((m : ℝ)^2 - 25) * q) := by
    rcases hcost with hc | ⟨hm11, hc⟩
    · rw [hc]
      nlinarith [mul_nonneg hnonneg (by linarith : 0 ≤ q)]
    · have h11 : (11 : ℝ) ≤ m := by exact_mod_cast hm11
      nlinarith [sq_nonneg ((m : ℝ) - 11),
        mul_nonneg hnonneg (show 0 ≤ q - 1 by linarith)]
  nlinarith

set_option exponentiation.threshold 1024 in
/-- Integer comparisons in the exclusion of nontrivial scalar multiples for
the window with reciprocal saturation constant 256. -/
theorem saturation_window_constants :
    (2 : ℕ)^668 < 44^123 ∧ 44^6 * 16^26 < 5^150 := by norm_num

#print axioms imprimitive_depth_bound
#print axioms saturation_window_constants

#print axioms saturated_determinant_gap
#print axioms exact_depth_seed

/-- The two possibilities for a rational half of the difference give a uniform
lower bound via the canonical-height parallelogram. Here `depth` is the minimum
11-adic depth times `log 11`, and `δ` is the abscissa-height error. -/
theorem even_index_parallelogram_bound {depth δ q₁ q₂ qMinus qPlus : ℝ}
    (hd : 0 ≤ depth) (hδ : 0 ≤ δ)
    (hpar : qMinus + qPlus = 2 * q₁ + 2 * q₂)
    (hhalves : (4 * depth - 4 * δ ≤ qMinus ∧ 0 ≤ qPlus) ∨
      (2 * depth - 4 * δ ≤ qMinus ∧ (depth - Real.log 10) / 2 - 4 * δ ≤ qPlus)) :
    5 / 2 * depth - 8 * δ - Real.log 10 / 2 ≤ 2 * q₁ + 2 * q₂ := by
  have h10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  rcases hhalves with ⟨hm, hp⟩ | ⟨hm, hp⟩ <;> linarith

/-- In the endpoint window the logarithmic height of the second seed is at
least three halves that of the first, with the explicit constant from the
quartic division polynomial and the uniform duplication estimate. -/
theorem even_index_log_height_gap {a₁ a₂ c depth q₁ q₂ : ℝ}
    (hdepth : 2 * Real.log a₁ + Real.log c ≤ depth)
    (h₁ : q₁ ≤ Real.log a₁ + Real.log 16 / 6)
    (h₂ : q₂ ≤ Real.log a₂ + Real.log 16 / 6)
    (hpar : 5 / 2 * depth - 8 * (Real.log 16 / 6) - Real.log 10 / 2 ≤
      2 * q₁ + 2 * q₂) :
    3 / 2 * Real.log a₁ + 5 / 4 * Real.log c - Real.log 16 - Real.log 10 / 4 ≤
      Real.log a₂ := by
  linarith

#print axioms even_index_parallelogram_bound
#print axioms even_index_log_height_gap

/-- The extra squareclass 2 in Q(i, √2)/Q(i) cannot occur when v₂(D) is odd. -/
theorem quartic_halving_valuation_obstruction {a b s D : ℚ} (hD : Odd (padicValRat 2 D))
    (him : D = 4 * (a * b)) (hre : s ^ 2 = 2 * (a ^ 2 - b ^ 2)) : False := by
  obtain ⟨k, hk⟩ := hD
  have hn : D ≠ 0 := by
    intro hz
    simp [hz] at hk
    omega
  have hab : a * b ≠ 0 := by
    intro hz
    exact hn (by simp [him, hz])
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
  have h2 : padicValRat 2 2 = 1 := padicValRat.self (by decide)
  have h4 : padicValRat 2 4 = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]
    norm_num
  rw [him, padicValRat.mul (by norm_num) hab, padicValRat.mul ha hb, h4] at hk
  have huv : padicValRat 2 a ≠ padicValRat 2 b := by omega
  have hsub : a ^ 2 - b ^ 2 ≠ 0 := by
    intro hz
    have hh := congrArg (padicValRat 2) (sub_eq_zero.mp hz)
    simp only [padicValRat.pow, Nat.cast_ofNat] at hh
    omega
  have hmin := padicValRat.add_eq_min (p := 2) (q := a ^ 2) (r := -(b ^ 2))
    (by simpa only [← sub_eq_add_neg] using hsub) (pow_ne_zero _ ha)
    (neg_ne_zero.mpr (pow_ne_zero _ hb)) (by simp [huv])
  rw [← sub_eq_add_neg] at hmin
  simp only [padicValRat.neg, padicValRat.pow, Nat.cast_ofNat] at hmin
  have h := congrArg (padicValRat 2) hre
  rw [padicValRat.pow, padicValRat.mul (by norm_num) hsub, h2, hmin] at h
  norm_num only [Nat.cast_ofNat] at h
  rcases le_total (padicValRat 2 a) (padicValRat 2 b) with hle | hle
  · rw [min_eq_left (by omega)] at h
    omega
  · rw [min_eq_right (by omega)] at h
    omega

#print axioms quartic_halving_valuation_obstruction

end
end FirstLinearHensel
