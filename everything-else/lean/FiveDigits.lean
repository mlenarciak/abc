import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Mathlib.RingTheory.Binomial
import Mathlib.GroupTheory.OrderOfElement

/-!
Selected finite steps of Note 109. The interpolation and size estimates
feeding the determinant comparison remain written arguments.
-/

namespace FiveDigits
open Finset Real

section Order

/-- In a possibly composite base the order divides both the
exponent and the totient. -/
theorem order_divisors {q k : ℕ} [NeZero q] (Y : ZMod q) (hk : k ≠ 0)
    (he : Y^k = 1) : orderOf Y ∣ k ∧ orderOf Y ∣ q.totient := by
  refine ⟨orderOf_dvd_iff_pow_eq_one.mpr he, ?_⟩
  have hu : IsUnit Y := IsUnit.of_pow_eq_one he hk
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [← ZMod.card_units_eq_totient]
  have hu' : hu.unit ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec] using
    congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hu'

/-- No condition on the relative sizes of the positive positions
is needed for this implication. -/
theorem last_digit {ι : Type*} {q k : ℕ} [NeZero q] (S : Finset ι) (m c : ι → ℕ)
    (Y : ℕ) (hk : k ≠ 0) (hm : ∀ i ∈ S, m i ≠ 0) (hc : Nat.Coprime k q.totient)
    (he : Y^k = 1 + ∑ i ∈ S, c i * q^(m i)) : (Y : ZMod q) = 1 := by
  have h : (Y : ZMod q)^k = 1 := by
    rw [← Nat.cast_pow, he, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    rw [sum_eq_zero (fun i hi => by
      simp [zero_pow (hm i hi)]), add_zero]
  obtain ⟨h₁,h₂⟩ := order_divisors _ hk h
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc h₁ h₂)

end Order

/-- The two logarithmic inequalities at the absolute cutoff. -/
theorem log_cutoff {k : ℝ} (hk : 10^21 ≤ k) :
    48 < log k ∧ 3500000000000 * (log k)^5 < k := by
  have hp : 0 < k := by linarith
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 10^21) hk
  have h₀ : 48 < log (10^21) ∧ log (10^21) < 49 := by
    rw [log_pow, log_ten_eq]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith [log_two_gt_d9, log_two_lt_d9, log_five_gt_d9, log_five_lt_d9]
  have hK := h₀.1.trans_le hlog
  have hKp : 0 < log k := by linarith
  refine ⟨hK, (log_lt_log_iff (by positivity) hp).mp ?_⟩
  have h₁ := log_lt_log (by norm_num : (0 : ℝ) < 3500000000000 * 49^5)
    (by norm_num : (3500000000000 : ℝ) * 49^5 < 10^21)
  have ht := log_le_sub_one_of_pos (show 0 < log k / 49 by positivity)
  rw [log_div hKp.ne' (by norm_num)] at ht
  rw [log_mul (by positivity) (by positivity), log_pow] at h₁ ⊢
  norm_num only [Nat.cast_ofNat] at h₁ hlog h₀ ⊢
  linarith [h₀.2]

/-- The last group is large enough uniformly in the initial height.
Here w represents b/A and the hypothesis is the first bound of (4). -/
theorem last_group {w k K : ℝ} (hK : 48 < K) (hk : 3500000000000 * K^5 < k)
    (h : 0.99*k ≤ w * (170*K)^3) :
    10^9 < w ∧ 500000*K^2 < w := by
  have hp : 0 < K := by linarith
  have h₀ : 500000*K^2 < w := by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hp.le 3)
    linarith [pow_pos hp 5]
  have h₁ : (48:ℝ)^2 < K^2 := by gcongr
  exact ⟨by linarith,h₀⟩

/-- All four lower bounds in (8) beat the corresponding factorial.
The expression R is the ratio of the grid size to the number of rows. -/
theorem rank_comparison {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 4) {R : ℝ}
    (h : (0.99:ℝ) * 3500000000000 * (if n = 4 then 1/3 else 3) ≤
      R * (9.03 * 1.001^7 * (min (n+1) 4).factorial *
        (if n = 4 then 80 else 55)^(min (n+1) 4) * 170^(4-n))) :
    (n+1).factorial < R := by
  interval_cases n <;> norm_num [Nat.factorial, min_def] at h ⊢ <;> linarith

/-- Each collision class contributes at most C times the degree of
the corresponding translate. -/
theorem collision_count {ι J : Type*} [DecidableEq J] (S : Finset ι) (f : ι → J)
    (deg : J → ℕ) {C N : ℕ}
    (h : ∀ j ∈ S.image f, (S.filter fun i => f i = j).card ≤ C * deg j)
    (hs : ∑ j ∈ S.image f, deg j ≤ N) : S.card ≤ C*N := by
  calc
    S.card = ∑ j ∈ S.image f, (S.filter fun i => f i = j).card := by
      exact card_eq_sum_card_image f S
    _ ≤ ∑ j ∈ S.image f, C * deg j := sum_le_sum h
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hs

section Determinant
open Matrix
variable {ι J R : Type*} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]
    [CommRing R]

/-- Row costs on an arbitrary common family combine with the precision
of the error rows. No primality or independence assumption is needed. -/
theorem weighted_determinant [IsDomain R] (A : Matrix ι J R) (B : Matrix J ι R)
    (E : Matrix ι ι R) {q : R} (hq : q ≠ 0) (b : ℕ) (c : J → ℕ)
    (hc : ∀ j, c j ≤ b) :
    q ^ (b * Fintype.card ι - ∑ j, (b - c j)) ∣
      (A * (diagonal (fun j => q^(c j)) * B) + q^b • E).det := by
  let D : Matrix J J R := diagonal fun j => q^(b - c j)
  let C : Matrix J J R := diagonal fun j => q^(c j)
  have hDC : D*C = q^b • (1 : Matrix J J R) := by
    unfold D C
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [← pow_add, Nat.sub_add_cancel (hc i)]
    simp [h]
  let L : Matrix (J ⊕ ι) (J ⊕ ι) R := fromBlocks D 0 0 1
  let M : Matrix (J ⊕ ι) (J ⊕ ι) R := fromBlocks 1 0 0 (q^b • (1 : Matrix ι ι R))
  have h : L * fromBlocks 1 (C*B) (-A) (q^b • E) = fromBlocks D B (-A) E * M := by
    unfold L M
    simp [fromBlocks_multiply, ← Matrix.mul_assoc, hDC, Matrix.smul_mul, Matrix.mul_smul]
  have hL : L.det = q ^ ∑ j, (b - c j) := by
    unfold L D
    rw [det_fromBlocks_zero₂₁, det_diagonal, det_one, mul_one, prod_pow_eq_pow_sum]
  have hM : M.det = q ^ (b * Fintype.card ι) := by
    unfold M
    rw [det_fromBlocks_zero₂₁, det_smul, pow_mul]
    simp
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, hL, hM, det_fromBlocks_one₁₁, Matrix.neg_mul,
    sub_neg_eq_add, add_comm, mul_comm _ (q ^ (b * Fintype.card ι))] at hd
  by_cases hle : (∑ j, (b - c j)) ≤ b * Fintype.card ι
  · refine ⟨(fromBlocks D B (-A) E).det, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (∑ j, (b - c j)) hq)
    change q ^ (∑ j, (b - c j)) * (A * (C * B) + q^b • E).det = _
    rw [hd, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), pow_zero]
  exact one_dvd _

end Determinant

section Nilpotent

variable {R : Type*} [CommRing R]

/-- Binomial expansion truncated just before the first guaranteed
zero power. The upper argument is allowed to be negative. -/
def trunc (t : R) (m : ℕ) (x : ℤ) : R :=
  ∑ i ∈ range (m+1), (Ring.choose (R := ℤ) x i : R) * t^i

theorem trunc_succ (t : R) (m : ℕ) (x : ℤ) (ht : t^(m+1) = 0) :
    trunc t m (x+1) = trunc t m x * (1+t) := by
  have hm : trunc t m x * t = ∑ i ∈ range m, (Ring.choose (R := ℤ) x i : R) * t^(i+1) := by
    unfold trunc
    rw [sum_mul, sum_range_succ]
    simp only [mul_assoc, ← pow_succ, ht, mul_zero, add_zero]
  rw [mul_add, mul_one, hm]
  unfold trunc
  rw [sum_range_succ', sum_range_succ' (fun i => (Ring.choose (R := ℤ) x i : R) * t^i)]
  simp only [Ring.choose_succ_succ, Int.cast_add, add_mul, sum_add_distrib,
    Ring.choose_zero_right, Int.cast_one, pow_zero]
  ring

theorem nilpotent_zpow (a : Rˣ) (m : ℕ) (x : ℤ)
    (ht : ((a : R)-1)^(m+1) = 0) :
    ((a^x : Rˣ) : R) = trunc ((a : R)-1) m x := by
  have h (y : ℤ) : trunc ((a : R)-1) m (y+1) = trunc ((a : R)-1) m y * (a : R) := by
    rw [trunc_succ _ _ _ ht, add_sub_cancel]
  induction x using Int.induction_on with
  | zero =>
    unfold trunc
    rw [sum_range_succ']
    simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Units.val_mul, h, ih]
  | pred n ih =>
    apply a.isUnit.mul_right_cancel
    rw [← Units.val_mul, ← zpow_add_one, ← h]
    simpa using ih

/-- A common-row expansion valid over the residue ring of any
composite modulus. The coefficients preceding the last factor in
each summand are independent of the evaluation point x. -/
theorem row_expansion (a : Rˣ) (m v : ℕ) (x : ℤ)
    (ht : ((a : R)-1)^(m+1) = 0) :
    (Ring.choose (R := ℤ) x v : R) * ((a^x : Rˣ) : R) =
    ∑ i ∈ range (m+1), ((i+v).choose v : R) * (a : R)^v * ((a : R)-1)^i *
      (Ring.choose (R := ℤ) x (i+v) : R) := by
  have h : ((a^x : Rˣ) : R) = (a : R)^v * trunc ((a : R)-1) m (x-v) := by
    rw [← nilpotent_zpow _ _ _ ht, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add, add_sub_cancel]
  rw [h]
  unfold trunc
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  have hh := Ring.choose_add_smul_choose (x - (v : ℤ)) i v
  rw [sub_add_cancel, nsmul_eq_mul] at hh
  have hcast := congrArg (Int.cast : ℤ → R) hh
  push_cast at hcast
  linear_combination - (a : R)^v * ((a : R)-1)^i * hcast

end Nilpotent

/-- The two factorial sums in the saving estimate (14). -/
theorem sum_bounds {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 4) :
    (∑ j ∈ range n, ((n-1).choose j : ℚ) / (j+1).factorial) ≤
      (if n = 4 then 73/24 else 13/6) ∧
    (∑ j ∈ range n, ((n-1).choose j : ℚ) / (j+2).factorial) ≤
      (if n = 4 then 17/15 else 7/8) := by
  interval_cases n <;> norm_num [Finset.sum_range_succ, Nat.choose, Nat.factorial]

/-- Comparison of the logarithmic lower and upper estimates. -/
theorem incompatible_sizes {n : ℕ} {K : ℝ} (hK : 48 < K) :
    0.257 + 3*0.002 + 0.001 + (if n = 4 then 0.340 else 0.412) <
      1 - (if n = 4 then 73/24 else 13/6)/(9*K) -
        (3.01/9)*(if n = 4 then 17/15 else 7/8) := by
  have hp : 0 < K := by linarith
  by_cases hn : n = 4
  · simp only [hn, if_true]
    field_simp
    linarith
  simp only [if_neg hn]
  field_simp
  linarith

end FiveDigits
