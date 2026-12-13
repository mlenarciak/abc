import MovingQuarterBound

/-!
# An effective four-seventeenths bound on benchmark square divisors

Neon derived the two auxiliary polynomials, the three size ranges, and the effective
constant in the December 9, 2026 multi-order Padé proof. The bounds below are exact.
-/

namespace BenchmarkFourSeventeenths

def P1 (z m : ℤ) : ℤ :=
  716625 * z ^ 4 + (-37004800 * m - 8922368) * z ^ 3 +
  (201160050 * m ^ 3 + 371034664 * m ^ 2 + 231287420 * m + 50856520) * z ^ 2 +
  (8293376 * m ^ 4 - 130141440 * m ^ 3 - 650890240 * m ^ 2 - 662771200 * m - 138252800) * z +
  (-6047 * m ^ 6 + 156520 * m ^ 5 - 3237780 * m ^ 4 + 14214200 * m ^ 3 +
    172563300 * m ^ 2 + 406406000 * m + 174538000)

def Q10 (z : ℤ) : ℤ :=
  716625 * z ^ 3 + 393757 * z ^ 2 + 78611 * z + 6047

def Q11 (z : ℤ) : ℤ :=
  -37004800 * z ^ 8 + 46263420 * z ^ 7 - 61406100 * z ^ 6 + 8762628 * z ^ 5 +
  3751860 * z ^ 4 - 2643130 * z ^ 3 - 238370 * z ^ 2 + 181410 * z + 36282

def R1 (z m : ℤ) : ℤ :=
  (201160050 * m + 371034664) * z ^ 10 + (8293376 * m ^ 2 - 130141440 * m - 650890240) * z ^ 9 +
  (-6047 * m ^ 4 + 156520 * m ^ 3 - 3237780 * m ^ 2 + 14214200 * m + 574883400) * z ^ 8 +
  (16586752 * m - 260282880) * z ^ 7 +
  (-12094 * m ^ 3 + 313040 * m ^ 2 - 6475560 * m + 28428400) * z ^ 6 +
  24880128 * z ^ 5 + (-18141 * m ^ 2 + 469560 * m - 9713340) * z ^ 4 +
  (-24188 * m + 626080) * z ^ 2 - 30235

def P2 (z m : ℤ) : ℤ :=
  21 * z ^ 2 + (-672 * m ^ 2 - 960 * m - 160) * z +
  (m ^ 4 - 15 * m ^ 3 + 210 * m ^ 2 + 1050 * m + 525)

def R2 (z m : ℤ) : ℤ :=
  (-672 * m - 960) * z ^ 7 + (m ^ 3 - 15 * m ^ 2 + 210 * m + 1050) * z ^ 6 - 672 * z ^ 5 +
  (m ^ 2 - 15 * m + 210) * z ^ 4 + (m - 15) * z ^ 2 + 1

/-- Exact integer Taylor identity for `P1` around `m * z^2 = 1` to second order in `m * z^2 - 1`. -/
theorem P1_taylor_identity (z m : ℤ) :
    z ^ 12 * P1 z m =
      (z - 1) ^ 13 * Q10 z + (m * z ^ 2 - 1) * (z - 1) ^ 5 * Q11 z +
      (m * z ^ 2 - 1) ^ 2 * R1 z m := by
  unfold P1 Q10 Q11 R1
  ring

/-- Exact integer Taylor identity for `P2` around `m * z^2 = 1`. -/
theorem P2_taylor_identity (z m : ℤ) :
    z ^ 8 * P2 z m = (z - 1) ^ 8 * (21 * z ^ 2 + 8 * z + 1) + (m * z ^ 2 - 1) * R2 z m := by
  unfold P2 R2
  ring

/-- `P1(z, m)` is odd whenever `z` is odd and `m` is even, hence nonzero. -/
theorem P1_odd_nonzero (z m : ℤ) (hz : Odd z) (hm : Even m) : P1 z m ≠ 0 := by
  rcases hz with ⟨a, rfl⟩
  rcases hm with ⟨r, rfl⟩
  intro h0
  have hcast : ((P1 (2 * a + 1) (r + r) : ℤ) : ZMod 2) = 0 := by rw [h0]; rfl
  have hz1 : ((2 * a + 1 : ℤ) : ZMod 2) = 1 := by
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  have hm0 : ((r + r : ℤ) : ZMod 2) = 0 := by
    push_cast
    have : (r : ZMod 2) + (r : ZMod 2) = 2 * (r : ZMod 2) := by ring
    rw [this]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  unfold P1 at hcast
  push_cast at hcast hz1 hm0
  rw [hz1, hm0] at hcast
  revert hcast
  decide

/-- `P2(z, m) ≡ 2 (mod 4)` whenever `z` is odd and `m ≡ 2 (mod 4)`, hence nonzero. -/
theorem P2_mod4_nonzero (z m : ℤ) (hz : Odd z) (hm : m % 4 = 2) : P2 z m ≠ 0 := by
  rcases hz with ⟨a, rfl⟩
  have hm_eq : m = 4 * (m / 4) + 2 := by omega
  intro h0
  have hcast : ((P2 (2 * a + 1) m : ℤ) : ZMod 4) = 0 := by rw [h0]; rfl
  have hm2 : ((m : ℤ) : ZMod 4) = 2 := by
    rw [hm_eq]; push_cast
    have h4 : (4 : ZMod 4) = 0 := rfl
    rw [h4, zero_mul, zero_add]
  have hz_cases : ((2 * a + 1 : ℤ) : ZMod 4) = 1 ∨ ((2 * a + 1 : ℤ) : ZMod 4) = 3 := by
    have h13 : (2 * a + 1) = 4 * ((2 * a + 1) / 4) + 1 ∨ (2 * a + 1) = 4 * ((2 * a + 1) / 4) + 3 := by omega
    rcases h13 with h1 | h3
    · left; rw [h1]; push_cast; have h4 : (4 : ZMod 4) = 0 := rfl; rw [h4, zero_mul, zero_add]
    · right; rw [h3]; push_cast; have h4 : (4 : ZMod 4) = 0 := rfl; rw [h4, zero_mul, zero_add]
  unfold P2 at hcast
  push_cast at hcast
  rw [hm2] at hcast
  rcases hz_cases with h1 | h3
  · push_cast at h1; rw [h1] at hcast; revert hcast; decide
  · push_cast at h3; rw [h3] at hcast; revert hcast; decide

/-- Uniform monomial bound in Regime 1 (`x^3 ≤ Z^4` and `Z^17 ≤ x^13`):
every monomial `Z^i * M^j` with `3 * i + 2 * j ≤ 12` satisfies `(Z^i * M^j)^17 ≤ 170^(17*j) * x^52`. -/
lemma regime1_monom_bound {x Z M : ℕ} (hx : 1 ≤ x) (hZpos : 0 < Z)
    (hrow : M * Z ^ 2 ≤ 170 * x ^ 2) (hlow : x ^ 3 ≤ Z ^ 4) (hhi : Z ^ 17 ≤ x ^ 13)
    {i j : ℕ} (hw : 3 * i + 2 * j ≤ 12) :
    (Z ^ i * M ^ j) ^ 17 ≤ 170 ^ (17 * j) * x ^ 52 := by
  have hstep1 : (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j) ≤ 170 ^ (17 * j) * Z ^ (17 * i) * x ^ (34 * j) := by
    calc (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j)
        = Z ^ (17 * i) * (M * Z ^ 2) ^ (17 * j) := by ring
      _ ≤ Z ^ (17 * i) * (170 * x ^ 2) ^ (17 * j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrow (17 * j))
      _ = 170 ^ (17 * j) * Z ^ (17 * i) * x ^ (34 * j) := by ring
  have hcmp : Z ^ (17 * i) * x ^ (34 * j) ≤ x ^ 52 * Z ^ (34 * j) := by
    by_cases hij : 2 * j ≤ i
    · have h1 : Z ^ (17 * (i - 2 * j)) ≤ x ^ (13 * (i - 2 * j)) := by
        calc Z ^ (17 * (i - 2 * j)) = (Z ^ 17) ^ (i - 2 * j) := by rw [pow_mul]
          _ ≤ (x ^ 13) ^ (i - 2 * j) := Nat.pow_le_pow_left hhi _
          _ = x ^ (13 * (i - 2 * j)) := by rw [← pow_mul]
      have hexp : 13 * (i - 2 * j) + 34 * j ≤ 52 := by omega
      have h2 : x ^ (13 * (i - 2 * j)) * x ^ (34 * j) ≤ x ^ 52 := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right hx hexp
      have hsplit : Z ^ (17 * i) = Z ^ (17 * (i - 2 * j)) * Z ^ (34 * j) := by
        rw [← pow_add]; congr 1; omega
      calc Z ^ (17 * i) * x ^ (34 * j)
          = (Z ^ (17 * (i - 2 * j)) * x ^ (34 * j)) * Z ^ (34 * j) := by rw [hsplit]; ring
        _ ≤ (x ^ (13 * (i - 2 * j)) * x ^ (34 * j)) * Z ^ (34 * j) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        _ ≤ x ^ 52 * Z ^ (34 * j) := Nat.mul_le_mul_right _ h2
    · have hij' : i < 2 * j := Nat.lt_of_not_ge hij
      by_cases h34 : 34 * j ≤ 52
      · have hxle : x ^ (34 * j) ≤ x ^ 52 := Nat.pow_le_pow_right hx h34
        have hZle : Z ^ (17 * i) ≤ Z ^ (34 * j) := Nat.pow_le_pow_right hZpos (by omega)
        calc Z ^ (17 * i) * x ^ (34 * j)
            ≤ Z ^ (34 * j) * x ^ 52 := Nat.mul_le_mul hZle hxle
          _ = x ^ 52 * Z ^ (34 * j) := by ring
      · have h34' : 52 < 34 * j := Nat.lt_of_not_ge h34
        have h4 : (x ^ (34 * j - 52)) ^ 4 ≤ (Z ^ (17 * (2 * j - i))) ^ 4 := by
          have hexp : 4 * (34 * j - 52) ≤ 3 * (17 * (2 * j - i)) := by omega
          calc (x ^ (34 * j - 52)) ^ 4 = x ^ (4 * (34 * j - 52)) := by rw [← pow_mul]; ring_nf
            _ ≤ x ^ (3 * (17 * (2 * j - i))) := Nat.pow_le_pow_right hx hexp
            _ = (x ^ 3) ^ (17 * (2 * j - i)) := by rw [pow_mul]
            _ ≤ (Z ^ 4) ^ (17 * (2 * j - i)) := Nat.pow_le_pow_left hlow _
            _ = (Z ^ (17 * (2 * j - i))) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
        have hcore : x ^ (34 * j - 52) ≤ Z ^ (17 * (2 * j - i)) := by
          by_contra hlt
          have hgt : Z ^ (17 * (2 * j - i)) < x ^ (34 * j - 52) := Nat.lt_of_not_ge hlt
          have := Nat.pow_lt_pow_left hgt (by norm_num : 4 ≠ 0)
          omega
        have hxsplit : x ^ (34 * j) = x ^ 52 * x ^ (34 * j - 52) := by
          rw [← pow_add]; congr 1; omega
        have hZsplit : Z ^ (34 * j) = Z ^ (17 * i) * Z ^ (17 * (2 * j - i)) := by
          rw [← pow_add]; congr 1; omega
        calc Z ^ (17 * i) * x ^ (34 * j)
            = (Z ^ (17 * i) * x ^ 52) * x ^ (34 * j - 52) := by rw [hxsplit]; ring
          _ ≤ (Z ^ (17 * i) * x ^ 52) * Z ^ (17 * (2 * j - i)) := Nat.mul_le_mul_left _ hcore
          _ = x ^ 52 * Z ^ (34 * j) := by rw [hZsplit]; ring
  have hfin : (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j) ≤ (170 ^ (17 * j) * x ^ 52) * Z ^ (34 * j) := by
    calc (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j)
        ≤ 170 ^ (17 * j) * (Z ^ (17 * i) * x ^ (34 * j)) := by linarith
      _ ≤ 170 ^ (17 * j) * (x ^ 52 * Z ^ (34 * j)) := Nat.mul_le_mul_left _ hcmp
      _ = (170 ^ (17 * j) * x ^ 52) * Z ^ (34 * j) := by ring
  exact Nat.le_of_mul_le_mul_right hfin (pow_pos hZpos _)

/-- Uniform monomial bound in Regime 2 (`x^13 ≤ Z^17` and `Z^9 ≤ x^8`):
every monomial `Z^i * M^j` of `P2` satisfies `(Z^i * M^j)^17 ≤ 170^(17*j) * x^32`. -/
lemma regime2_monom_bound {x Z M : ℕ} (hx : 1 ≤ x) (hZpos : 0 < Z)
    (hrow : M * Z ^ 2 ≤ 170 * x ^ 2) (hlow : x ^ 13 ≤ Z ^ 17) (hhi : Z ^ 9 ≤ x ^ 8)
    {i j : ℕ} (hcase : (i = 0 ∧ j ≤ 4) ∨ (i = 1 ∧ j ≤ 2) ∨ (i = 2 ∧ j = 0)) :
    (Z ^ i * M ^ j) ^ 17 ≤ 170 ^ (17 * j) * x ^ 32 := by
  have hstep1 : (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j) ≤ 170 ^ (17 * j) * Z ^ (17 * i) * x ^ (34 * j) := by
    calc (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j)
        = Z ^ (17 * i) * (M * Z ^ 2) ^ (17 * j) := by ring
      _ ≤ Z ^ (17 * i) * (170 * x ^ 2) ^ (17 * j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrow (17 * j))
      _ = 170 ^ (17 * j) * Z ^ (17 * i) * x ^ (34 * j) := by ring
  have hcmp : Z ^ (17 * i) * x ^ (34 * j) ≤ x ^ 32 * Z ^ (34 * j) := by
    rcases hcase with ⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, rfl⟩
    · simp only [mul_zero, pow_zero, one_mul]
      by_cases h34 : 34 * j ≤ 32
      · have h1 : x ^ (34 * j) ≤ x ^ 32 := Nat.pow_le_pow_right hx h34
        have h2 : 1 ≤ Z ^ (34 * j) := Nat.one_le_pow _ _ hZpos
        calc x ^ (34 * j) ≤ x ^ 32 * 1 := by linarith
          _ ≤ x ^ 32 * Z ^ (34 * j) := Nat.mul_le_mul_left _ h2
      · have h34' : 32 < 34 * j := Nat.lt_of_not_ge h34
        have hexp : 34 * j - 32 ≤ 26 * j := by omega
        have hxsplit : x ^ (34 * j) = x ^ 32 * x ^ (34 * j - 32) := by
          rw [← pow_add]; congr 1; omega
        have hlow2 : x ^ (26 * j) ≤ Z ^ (34 * j) := by
          calc x ^ (26 * j) = (x ^ 13) ^ (2 * j) := by rw [← pow_mul]; congr 1; ring
            _ ≤ (Z ^ 17) ^ (2 * j) := Nat.pow_le_pow_left hlow _
            _ = Z ^ (34 * j) := by rw [← pow_mul]; congr 1; ring
        rw [hxsplit]
        exact Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_right hx hexp) hlow2)
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [mul_zero, pow_zero, mul_one]
        have h9 : (Z ^ 17) ^ 9 ≤ (x ^ 16) ^ 9 := by
          calc (Z ^ 17) ^ 9 = (Z ^ 9) ^ 17 := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (x ^ 8) ^ 17 := Nat.pow_le_pow_left hhi 17
            _ = x ^ (8 * 17) := by rw [← pow_mul]
            _ ≤ x ^ (16 * 9) := Nat.pow_le_pow_right hx (by omega)
            _ = (x ^ 16) ^ 9 := by rw [pow_mul]
        have h16 : Z ^ 17 ≤ x ^ 16 := by
          by_contra hlt
          have := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega : 9 ≠ 0)
          omega
        exact le_trans h16 (Nat.pow_le_pow_right hx (by omega))
      · have hj1 : j = 1 ∨ j = 2 := by omega
        rcases hj1 with rfl | rfl
        · have h1 : Z ^ 17 * x ^ 34 = x ^ 32 * (Z ^ 17 * x ^ 2) := by ring
          have h2 : x ^ 2 ≤ Z ^ 17 := le_trans (Nat.pow_le_pow_right hx (by norm_num : 2 ≤ 13)) hlow
          have h3 : Z ^ 17 * x ^ 2 ≤ Z ^ 34 := by
            calc Z ^ 17 * x ^ 2 ≤ Z ^ 17 * Z ^ 17 := Nat.mul_le_mul_left _ h2
              _ = Z ^ 34 := by ring
          rw [h1]
          exact Nat.mul_le_mul_left _ h3
        · have h1 : Z ^ 17 * x ^ 68 = x ^ 32 * (Z ^ 17 * x ^ 36) := by ring
          have h2 : x ^ 36 ≤ Z ^ 51 := by
            calc x ^ 36 ≤ x ^ 39 := Nat.pow_le_pow_right hx (by norm_num)
              _ = (x ^ 13) ^ 3 := by rw [← pow_mul]
              _ ≤ (Z ^ 17) ^ 3 := Nat.pow_le_pow_left hlow 3
              _ = Z ^ 51 := by rw [← pow_mul]
          have h3 : Z ^ 17 * x ^ 36 ≤ Z ^ 68 := by
            calc Z ^ 17 * x ^ 36 ≤ Z ^ 17 * Z ^ 51 := Nat.mul_le_mul_left _ h2
              _ = Z ^ 68 := by ring
          rw [h1]
          exact Nat.mul_le_mul_left _ h3
    · simp only [mul_zero, pow_zero, mul_one]
      change Z ^ 34 ≤ x ^ 32
      have h9 : (Z ^ 17) ^ 9 ≤ (x ^ 16) ^ 9 := by
        calc (Z ^ 17) ^ 9 = (Z ^ 9) ^ 17 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (x ^ 8) ^ 17 := Nat.pow_le_pow_left hhi 17
          _ = x ^ (8 * 17) := by rw [← pow_mul]
          _ ≤ x ^ (16 * 9) := Nat.pow_le_pow_right hx (by omega)
          _ = (x ^ 16) ^ 9 := by rw [pow_mul]
      have h16 : Z ^ 17 ≤ x ^ 16 := by
        by_contra hlt
        have := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hlt) (by omega : 9 ≠ 0)
        omega
      calc Z ^ 34 = (Z ^ 17) ^ 2 := by ring
        _ ≤ (x ^ 16) ^ 2 := Nat.pow_le_pow_left h16 2
        _ = x ^ 32 := by ring
  have hfin : (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j) ≤ (170 ^ (17 * j) * x ^ 32) * Z ^ (34 * j) := by
    calc (Z ^ i * M ^ j) ^ 17 * Z ^ (34 * j)
        ≤ 170 ^ (17 * j) * (Z ^ (17 * i) * x ^ (34 * j)) := by linarith
      _ ≤ 170 ^ (17 * j) * (x ^ 32 * Z ^ (34 * j)) := Nat.mul_le_mul_left _ hcmp
      _ = (170 ^ (17 * j) * x ^ 32) * Z ^ (34 * j) := by ring
  exact Nat.le_of_mul_le_mul_right hfin (pow_pos hZpos _)

/-- Raise the weighted sum of monomial bounds back to a natural-number inequality. -/
lemma sum_bound_rpow {n : ℕ} (hn : 0 < n) (A B C : ℕ)
    (h : (A : ℝ) ≤ (C : ℝ) * (B : ℝ) ^ (1 / (n : ℝ))) :
    A ^ n ≤ C ^ n * B := by
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpow : ((A : ℝ)) ^ n ≤ ((C : ℝ) * (B : ℝ) ^ (1 / (n : ℝ))) ^ n :=
    pow_le_pow_left₀ (Nat.cast_nonneg A) h n
  rw [mul_pow, ← Real.rpow_natCast ((B : ℝ) ^ (1 / (n : ℝ))) n, ← Real.rpow_mul hB0] at hpow
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [one_div_mul_cancel hne, Real.rpow_one] at hpow
  exact_mod_cast hpow

lemma nat_rpow_from_pow {n : ℕ} (hn : 0 < n) {a c B : ℕ} (h : a ^ n ≤ c ^ n * B) :
    (a : ℝ) ≤ (c : ℝ) * (B : ℝ) ^ (1 / (n : ℝ)) := by
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hC0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have h1 : ((a : ℝ) ^ n) ^ (1 / (n : ℝ)) ≤ ((c : ℝ) ^ n * (B : ℝ)) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)
  rw [← Real.rpow_natCast (a : ℝ) n, ← Real.rpow_mul (Nat.cast_nonneg a), mul_one_div_cancel hne, Real.rpow_one] at h1
  rw [Real.mul_rpow (by positivity) hB0, ← Real.rpow_natCast (c : ℝ) n, ← Real.rpow_mul hC0,
      mul_one_div_cancel hne, Real.rpow_one] at h1
  exact h1

/-- Weighted coefficient sum for the order-thirteen polynomial. -/
def C1_const : ℕ := 179546685346913313
/-- Weighted coefficient sum for the order-eight polynomial. -/
def C2_const : ℕ := 934737206

/-- Standalone Regime 2 size bound `|P2 z m|^17 ≤ C2_const^17 * x^32`. -/
lemma regime2_P2_nat_bound {x : ℕ} {z m : ℤ}
    (hx1 : 1 ≤ x) (hZpos : 0 < z.natAbs) (hM_eq : (m.natAbs : ℤ) = m)
    (hrow_le : m.natAbs * z.natAbs ^ 2 ≤ 170 * x ^ 2)
    (hR2 : x ^ 13 ≤ z.natAbs ^ 17) (hZ9_le : z.natAbs ^ 9 ≤ x ^ 8) :
    (P2 z m).natAbs ^ 17 ≤ C2_const ^ 17 * x ^ 32 := by
  set Z : ℕ := z.natAbs
  set M : ℕ := m.natAbs
  have hm_le : ∀ i j : ℕ, ((i = 0 ∧ j ≤ 4) ∨ (i = 1 ∧ j ≤ 2) ∨ (i = 2 ∧ j = 0)) →
      ((Z ^ i * M ^ j : ℕ) : ℝ) ≤ (170 : ℝ) ^ j * ((x ^ 32 : ℕ) : ℝ) ^ (1 / (17 : ℝ)) := by
    intro i j hcase
    have hbnd := regime2_monom_bound hx1 hZpos hrow_le hR2 hZ9_le hcase
    have hr := nat_rpow_from_pow (by norm_num : 0 < 17) (a := Z ^ i * M ^ j) (c := 170 ^ j) (B := x ^ 32) (by
      simpa [pow_mul, mul_comm] using hbnd)
    simpa using hr
  have hP2_real : ((P2 z m).natAbs : ℝ) ≤ (C2_const : ℝ) * ((x ^ 32 : ℕ) : ℝ) ^ (1 / (17 : ℝ)) := by
    have habs : ((P2 z m).natAbs : ℝ) = |(P2 z m : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
    have hzr : |(z : ℝ)| = (Z : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have htri : |(P2 z m : ℝ)| ≤
        21 * ((Z ^ 2 * M ^ 0 : ℕ) : ℝ) + 672 * ((Z ^ 1 * M ^ 2 : ℕ) : ℝ) +
        960 * ((Z ^ 1 * M ^ 1 : ℕ) : ℝ) + 160 * ((Z ^ 1 * M ^ 0 : ℕ) : ℝ) +
        1 * ((Z ^ 0 * M ^ 4 : ℕ) : ℝ) + 15 * ((Z ^ 0 * M ^ 3 : ℕ) : ℝ) +
        210 * ((Z ^ 0 * M ^ 2 : ℕ) : ℝ) + 1050 * ((Z ^ 0 * M ^ 1 : ℕ) : ℝ) +
        525 * ((Z ^ 0 * M ^ 0 : ℕ) : ℝ) := by
      unfold P2
      push_cast
      have hzb : -(Z : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (Z : ℝ) := abs_le.mp (le_of_eq hzr)
      have hmb : (m : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq.symm
      have hz2r : (z : ℝ) ^ 2 = (Z : ℝ) ^ 2 := by rw [← sq_abs (z : ℝ), hzr]
      rw [hmb, hz2r, abs_le]
      constructor <;> nlinarith [hzb.1, hzb.2, sq_nonneg (Z : ℝ), sq_nonneg (M : ℝ),
                                 Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) Z,
                                 pow_nonneg (Nat.cast_nonneg (α := ℝ) M) 3,
                                 pow_nonneg (Nat.cast_nonneg (α := ℝ) M) 4]
    have b20 := hm_le 2 0 (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have b12 := hm_le 1 2 (Or.inr (Or.inl ⟨rfl, by norm_num⟩))
    have b11 := hm_le 1 1 (Or.inr (Or.inl ⟨rfl, by norm_num⟩))
    have b10 := hm_le 1 0 (Or.inr (Or.inl ⟨rfl, by norm_num⟩))
    have b04 := hm_le 0 4 (Or.inl ⟨rfl, by norm_num⟩)
    have b03 := hm_le 0 3 (Or.inl ⟨rfl, by norm_num⟩)
    have b02 := hm_le 0 2 (Or.inl ⟨rfl, by norm_num⟩)
    have b01 := hm_le 0 1 (Or.inl ⟨rfl, by norm_num⟩)
    have b00 := hm_le 0 0 (Or.inl ⟨rfl, by norm_num⟩)
    unfold C2_const
    norm_num at htri b20 b12 b11 b10 b04 b03 b02 b01 b00 ⊢
    linarith only [htri, b20, b12, b11, b10, b04, b03, b02, b01, b00]
  exact sum_bound_rpow (by norm_num : 0 < 17) _ _ _ hP2_real

/-- Standalone Regime 1 size bound `|P1 z m|^17 ≤ C1_const^17 * x^52`. -/
lemma regime1_P1_nat_bound {x : ℕ} {z m : ℤ}
    (hx1 : 1 ≤ x) (hZpos : 0 < z.natAbs) (hM_eq : (m.natAbs : ℤ) = m)
    (hrow_le : m.natAbs * z.natAbs ^ 2 ≤ 170 * x ^ 2)
    (hlow_nat : x ^ 3 ≤ z.natAbs ^ 4) (hZ17_le : z.natAbs ^ 17 ≤ x ^ 13) :
    (P1 z m).natAbs ^ 17 ≤ C1_const ^ 17 * x ^ 52 := by
  set Z : ℕ := z.natAbs
  set M : ℕ := m.natAbs
  have hm_le : ∀ i j : ℕ, 3 * i + 2 * j ≤ 12 →
      ((Z ^ i * M ^ j : ℕ) : ℝ) ≤ (170 : ℝ) ^ j * ((x ^ 52 : ℕ) : ℝ) ^ (1 / (17 : ℝ)) := by
    intro i j hw
    have hbnd := regime1_monom_bound hx1 hZpos hrow_le hlow_nat hZ17_le hw
    have hr := nat_rpow_from_pow (by norm_num : 0 < 17) (a := Z ^ i * M ^ j) (c := 170 ^ j) (B := x ^ 52) (by
      simpa [pow_mul, mul_comm] using hbnd)
    simpa using hr
  have hP1_real : ((P1 z m).natAbs : ℝ) ≤ (C1_const : ℝ) * ((x ^ 52 : ℕ) : ℝ) ^ (1 / (17 : ℝ)) := by
    have habs : ((P1 z m).natAbs : ℝ) = |(P1 z m : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs]
    have hzr : |(z : ℝ)| = (Z : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have htri : |(P1 z m : ℝ)| ≤
        716625 * ((Z ^ 4 * M ^ 0 : ℕ) : ℝ) +
        37004800 * ((Z ^ 3 * M ^ 1 : ℕ) : ℝ) + 8922368 * ((Z ^ 3 * M ^ 0 : ℕ) : ℝ) +
        201160050 * ((Z ^ 2 * M ^ 3 : ℕ) : ℝ) + 371034664 * ((Z ^ 2 * M ^ 2 : ℕ) : ℝ) +
        231287420 * ((Z ^ 2 * M ^ 1 : ℕ) : ℝ) + 50856520 * ((Z ^ 2 * M ^ 0 : ℕ) : ℝ) +
        8293376 * ((Z ^ 1 * M ^ 4 : ℕ) : ℝ) + 130141440 * ((Z ^ 1 * M ^ 3 : ℕ) : ℝ) +
        650890240 * ((Z ^ 1 * M ^ 2 : ℕ) : ℝ) + 662771200 * ((Z ^ 1 * M ^ 1 : ℕ) : ℝ) +
        138252800 * ((Z ^ 1 * M ^ 0 : ℕ) : ℝ) +
        6047 * ((Z ^ 0 * M ^ 6 : ℕ) : ℝ) + 156520 * ((Z ^ 0 * M ^ 5 : ℕ) : ℝ) +
        3237780 * ((Z ^ 0 * M ^ 4 : ℕ) : ℝ) + 14214200 * ((Z ^ 0 * M ^ 3 : ℕ) : ℝ) +
        172563300 * ((Z ^ 0 * M ^ 2 : ℕ) : ℝ) + 406406000 * ((Z ^ 0 * M ^ 1 : ℕ) : ℝ) +
        174538000 * ((Z ^ 0 * M ^ 0 : ℕ) : ℝ) := by
      unfold P1
      push_cast
      have hzb : -(Z : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (Z : ℝ) := abs_le.mp (le_of_eq hzr)
      have hmb : (m : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq.symm
      have hz2r : (z : ℝ) ^ 2 = (Z : ℝ) ^ 2 := by rw [← sq_abs (z : ℝ), hzr]
      have hz3b : -((Z : ℝ) ^ 3) ≤ (z : ℝ) ^ 3 ∧ (z : ℝ) ^ 3 ≤ (Z : ℝ) ^ 3 := by
        have : |(z : ℝ) ^ 3| = (Z : ℝ) ^ 3 := by rw [abs_pow, hzr]
        exact abs_le.mp (le_of_eq this)
      have hz4r : (z : ℝ) ^ 4 = (Z : ℝ) ^ 4 := by
        calc (z : ℝ) ^ 4 = ((z : ℝ) ^ 2) ^ 2 := by ring
          _ = ((Z : ℝ) ^ 2) ^ 2 := by rw [hz2r]
          _ = (Z : ℝ) ^ 4 := by ring
      rw [hmb, hz4r, hz2r, abs_le]
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
      have hM2 : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
      have hM3 : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
      have hM4 : (0 : ℝ) ≤ (M : ℝ) ^ 4 := by positivity
      have hM5 : (0 : ℝ) ≤ (M : ℝ) ^ 5 := by positivity
      have hM6 : (0 : ℝ) ≤ (M : ℝ) ^ 6 := by positivity
      have hZ2 : (0 : ℝ) ≤ (Z : ℝ) ^ 2 := by positivity
      have hZ4 : (0 : ℝ) ≤ (Z : ℝ) ^ 4 := by positivity
      constructor <;> nlinarith [hzb.1, hzb.2, hz3b.1, hz3b.2,
                                 mul_nonneg hZ2 hM3, mul_nonneg hZ2 hM2, mul_nonneg hZ2 hM0]
    have b40 := hm_le 4 0 (by norm_num)
    have b31 := hm_le 3 1 (by norm_num)
    have b30 := hm_le 3 0 (by norm_num)
    have b23 := hm_le 2 3 (by norm_num)
    have b22 := hm_le 2 2 (by norm_num)
    have b21 := hm_le 2 1 (by norm_num)
    have b20 := hm_le 2 0 (by norm_num)
    have b14 := hm_le 1 4 (by norm_num)
    have b13 := hm_le 1 3 (by norm_num)
    have b12 := hm_le 1 2 (by norm_num)
    have b11 := hm_le 1 1 (by norm_num)
    have b10 := hm_le 1 0 (by norm_num)
    have b06 := hm_le 0 6 (by norm_num)
    have b05 := hm_le 0 5 (by norm_num)
    have b04 := hm_le 0 4 (by norm_num)
    have b03 := hm_le 0 3 (by norm_num)
    have b02 := hm_le 0 2 (by norm_num)
    have b01 := hm_le 0 1 (by norm_num)
    have b00 := hm_le 0 0 (by norm_num)
    unfold C1_const
    norm_num at htri b40 b31 b30 b23 b22 b21 b20 b14 b13 b12 b11 b10 b06 b05 b04 b03 b02 b01 b00 ⊢
    linarith only [htri, b40, b31, b30, b23, b22, b21, b20, b14, b13, b12, b11, b10, b06, b05, b04, b03, b02, b01, b00]
  exact sum_bound_rpow (by norm_num : 0 < 17) _ _ _ hP1_real

lemma const_ineqs :
    C1_const < 170 ^ 13 ∧
    C2_const < 170 ^ 8 ∧
    C1_const ^ 17 < (29 ^ 227) ^ 16 ∧
    C2_const ^ 17 < (29 ^ 227) ^ 2 ∧
    C1_const ^ 17 < (170 ^ 5) ^ 17 * (29 ^ 227) ^ 2 ∧
    170 ^ 9 < (29 ^ 227) ^ 16 := by
  unfold C1_const C2_const
  norm_num

/-- The order-thirteen and order-eight auxiliary polynomials give the uniform exponent
`4/17` on all benchmark rows with `b ≥ 227` and `|z|^4 ≥ (29^b)^3`. -/
theorem effective_cutoff (b k : ℕ) (hb : 227 ≤ b)
    (z m : ℤ) (hz_odd : Odd z) (hz_cop : ¬ ((29 : ℤ) ∣ z))
    (hm_mod : m % 4 = 2) (hm_ge : 2 ≤ m)
    (hrow : m * z ^ 2 = 169 * ((29 : ℤ) ^ b) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ b) ^ 3 ≤ |z| ^ 4)
    (hdvd : ((29 : ℤ) ^ k) ∣ (z - 1)) :
    (29 ^ k) ^ 17 < 170 ^ 17 * (29 ^ b) ^ 4 := by
  set x : ℕ := 29 ^ b
  set t : ℕ := 29 ^ k
  set Z : ℕ := z.natAbs
  set M : ℕ := m.natAbs
  have hx_ge : 29 ^ 227 ≤ x := Nat.pow_le_pow_right (by norm_num) hb
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx_ge
  have hM_eq : (M : ℤ) = m := Int.natAbs_of_nonneg (by omega)
  have hZ_eq : (Z : ℤ) = |z| := Int.natCast_natAbs z
  have hZ2 : (Z : ℤ) ^ 2 = z ^ 2 := by rw [hZ_eq, sq_abs]
  have hrow_nat : M * Z ^ 2 = 169 * x ^ 2 + 1 := by
    have h1 : ((M * Z ^ 2 : ℕ) : ℤ) = ((169 * x ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast; rw [hM_eq, hZ2]; exact hrow
    exact_mod_cast h1
  have hrow_le : M * Z ^ 2 ≤ 170 * x ^ 2 := by
    have : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx1
    omega
  have hZpos : 0 < Z := by
    by_contra h0
    have : Z = 0 := by omega
    rw [this] at hrow_nat
    omega
  have hlow_nat : x ^ 3 ≤ Z ^ 4 := by
    have h1 : ((x ^ 3 : ℕ) : ℤ) ≤ ((Z ^ 4 : ℕ) : ℤ) := by
      push_cast; rw [hZ_eq]; exact hlarge
    exact_mod_cast h1
  have hcop_nat : Nat.Coprime 29 Z := by
    have hp29 : Nat.Prime 29 := by norm_num
    rw [hp29.coprime_iff_not_dvd]
    intro h29
    apply hz_cop
    exact Int.natCast_dvd.mpr h29
  have hc := const_ineqs
  -- Case split into the three regimes:
  --   Regime 3: x^8 ≤ Z^9
  --   Regime 2: x^13 ≤ Z^17 ∧ Z^9 < x^8
  --   Regime 1: Z^17 < x^13
  by_cases hR3 : x ^ 8 ≤ Z ^ 9
  · -- Regime 3: `m^9 ≤ 170^9 * x^2`, and `29^(min k (2*b)) ∣ (m - 1)`
    have hM9 : M ^ 9 ≤ 170 ^ 9 * x ^ 2 := by
      have hmul : M ^ 9 * x ^ 16 ≤ (170 ^ 9 * x ^ 2) * x ^ 16 := by
        calc M ^ 9 * x ^ 16 = M ^ 9 * (x ^ 8) ^ 2 := by ring
          _ ≤ M ^ 9 * (Z ^ 9) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR3 2)
          _ = (M * Z ^ 2) ^ 9 := by ring
          _ ≤ (170 * x ^ 2) ^ 9 := Nat.pow_le_pow_left hrow_le 9
          _ = (170 ^ 9 * x ^ 2) * x ^ 16 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    set e := min k (2 * b)
    have he_k : (29 : ℤ) ^ e ∣ (z - 1) :=
      dvd_trans (pow_dvd_pow (29 : ℤ) (min_le_left k (2 * b))) hdvd
    have he_z2 : (29 : ℤ) ^ e ∣ (z ^ 2 - 1) := by
      have : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left he_k _
    have he_x2 : (29 : ℤ) ^ e ∣ ((29 : ℤ) ^ b) ^ 2 := by
      rw [← pow_mul, mul_comm]
      exact pow_dvd_pow (29 : ℤ) (min_le_right k (2 * b))
    have he_m1 : (29 : ℤ) ^ e ∣ (m - 1) := by
      have hrel : m - 1 = 169 * ((29 : ℤ) ^ b) ^ 2 - m * (z ^ 2 - 1) := by linarith
      rw [hrel]
      exact dvd_sub (dvd_mul_of_dvd_right he_x2 169) (dvd_mul_of_dvd_right he_z2 m)
    have hM_ge2 : 2 ≤ M := by omega
    have he_le : 29 ^ e ≤ M - 1 := by
      have h1 : ((29 ^ e : ℕ) : ℤ) ∣ ((M - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), hM_eq]; simpa using he_m1
      exact Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp h1)
    have he_lt_M : 29 ^ e < M := by omega
    by_cases hkb : 2 * b ≤ k
    · have heq : e = 2 * b := min_eq_right hkb
      rw [heq] at he_lt_M
      have hx2_lt : x ^ 2 < M := by simpa [x, pow_mul, mul_comm] using he_lt_M
      have h18 : x ^ 18 < M ^ 9 := by
        calc x ^ 18 = (x ^ 2) ^ 9 := by ring
          _ < M ^ 9 := Nat.pow_lt_pow_left hx2_lt (by norm_num)
      have h16 : x ^ 16 < 170 ^ 9 := by
        have : x ^ 16 * x ^ 2 < 170 ^ 9 * x ^ 2 := by linarith
        exact Nat.lt_of_mul_lt_mul_right this
      have hx16_ge : (29 ^ 227) ^ 16 ≤ x ^ 16 := Nat.pow_le_pow_left hx_ge 16
      omega
    · have heq : e = k := min_eq_left (by omega)
      rw [heq] at he_lt_M
      have ht9 : t ^ 9 < 170 ^ 9 * x ^ 2 :=
        lt_of_lt_of_le (Nat.pow_lt_pow_left he_lt_M (by norm_num)) hM9
      have hpow9 : (t ^ 17) ^ 9 < (170 ^ 17 * x ^ 4) ^ 9 := by
        calc (t ^ 17) ^ 9 = (t ^ 9) ^ 17 := by ring
          _ < (170 ^ 9 * x ^ 2) ^ 17 := Nat.pow_lt_pow_left ht9 (by norm_num)
          _ = 170 ^ 153 * x ^ 34 := by ring
          _ ≤ 170 ^ 153 * x ^ 36 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx1 (by norm_num))
          _ = (170 ^ 17 * x ^ 4) ^ 9 := by ring
      by_contra hge
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 9
      omega
  · have hZ9_le : Z ^ 9 ≤ x ^ 8 := Nat.le_of_lt (Nat.lt_of_not_ge hR3)
    by_cases hR2 : x ^ 13 ≤ Z ^ 17
    · -- Regime 2: use `P2` (9 monomials, `P2 % 4 = 2 ⇒ P2 ≠ 0`, `|P2|^17 ≤ C2^17 * x^32`)
      have hP2_nat : (P2 z m).natAbs ^ 17 ≤ C2_const ^ 17 * x ^ 32 :=
        regime2_P2_nat_bound hx1 hZpos hM_eq hrow_le hR2 hZ9_le
      -- Exact divisibility: `29^(min (8*k) (2*b)) ∣ P2 z m`
      set e := min (8 * k) (2 * b)
      have hd1 : (29 : ℤ) ^ e ∣ (z - 1) ^ 8 := by
        have h1 : (29 : ℤ) ^ (8 * k) ∣ (z - 1) ^ 8 := by
          rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 8
        exact dvd_trans (pow_dvd_pow (29 : ℤ) (min_le_left _ _)) h1
      have hd2 : (29 : ℤ) ^ e ∣ (m * z ^ 2 - 1) := by
        have h1 : m * z ^ 2 - 1 = 169 * ((29 : ℤ) ^ b) ^ 2 := by linarith
        rw [h1, ← pow_mul, mul_comm b 2]
        exact dvd_mul_of_dvd_right (pow_dvd_pow (29 : ℤ) (min_le_right _ _)) 169
      have hd_prod : (29 : ℤ) ^ e ∣ (z ^ 8 * P2 z m) := by
        rw [P2_taylor_identity]
        exact dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _)
      have hcop_e : Nat.Coprime (29 ^ e) (Z ^ 8) := (hcop_nat.pow_left e).pow_right 8
      have hd_nat : 29 ^ e ∣ (P2 z m).natAbs := by
        have h1 : 29 ^ e ∣ (Z ^ 8 * (P2 z m).natAbs) := by
          have : ((29 ^ e : ℕ) : ℤ) ∣ (z ^ 8 * P2 z m) := by simpa using hd_prod
          have h2 := Int.natCast_dvd.mp this
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
        exact hcop_e.dvd_of_dvd_mul_left h1
      have hP2_pos : 0 < (P2 z m).natAbs := Int.natAbs_pos.mpr (P2_mod4_nonzero z m hz_odd hm_mod)
      have he_le : 29 ^ e ≤ (P2 z m).natAbs := Nat.le_of_dvd hP2_pos hd_nat
      by_cases h8k : 2 * b ≤ 8 * k
      · have heq : e = 2 * b := min_eq_right h8k
        rw [heq] at he_le
        have hx2_le : x ^ 2 ≤ (P2 z m).natAbs := by simpa [x, pow_mul, mul_comm] using he_le
        have hx34 : x ^ 34 ≤ C2_const ^ 17 * x ^ 32 := by
          calc x ^ 34 = (x ^ 2) ^ 17 := by ring
            _ ≤ (P2 z m).natAbs ^ 17 := Nat.pow_le_pow_left hx2_le 17
            _ ≤ C2_const ^ 17 * x ^ 32 := hP2_nat
        have hx2_c : x ^ 2 ≤ C2_const ^ 17 := by
          have : x ^ 2 * x ^ 32 ≤ C2_const ^ 17 * x ^ 32 := by linarith
          exact Nat.le_of_mul_le_mul_right this (by positivity)
        have hx2_ge : (29 ^ 227) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge 2
        omega
      · have heq : e = 8 * k := min_eq_left (by omega)
        rw [heq] at he_le
        have ht8 : t ^ 8 ≤ (P2 z m).natAbs := by simpa [t, pow_mul, mul_comm] using he_le
        have hpow8 : (t ^ 17) ^ 8 < (170 ^ 17 * x ^ 4) ^ 8 := by
          calc (t ^ 17) ^ 8 = (t ^ 8) ^ 17 := by ring
            _ ≤ (P2 z m).natAbs ^ 17 := Nat.pow_le_pow_left ht8 17
            _ ≤ C2_const ^ 17 * x ^ 32 := hP2_nat
            _ < (170 ^ 8) ^ 17 * x ^ 32 :=
                Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hc.2.1 (by norm_num)) (by positivity)
            _ = (170 ^ 17 * x ^ 4) ^ 8 := by ring
        by_contra hge
        have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 8
        omega
    · -- Regime 1: `Z^17 < x^13` and `x^3 ≤ Z^4`, use `P1` (19 monomials, odd ⇒ `P1 ≠ 0`, `|P1|^17 ≤ C1^17 * x^52`)
      have hZ17_le : Z ^ 17 ≤ x ^ 13 := Nat.le_of_lt (Nat.lt_of_not_ge hR2)
      have hP1_nat : (P1 z m).natAbs ^ 17 ≤ C1_const ^ 17 * x ^ 52 :=
        regime1_P1_nat_bound hx1 hZpos hM_eq hrow_le hlow_nat hZ17_le
      -- Exact divisibility: `29^(min (13*k) (min (2*b + 5*k) (4*b))) ∣ P1 z m`
      set e := min (13 * k) (min (2 * b + 5 * k) (4 * b))
      have hd1 : (29 : ℤ) ^ e ∣ (z - 1) ^ 13 := by
        have h1 : (29 : ℤ) ^ (13 * k) ∣ (z - 1) ^ 13 := by
          rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 13
        exact dvd_trans (pow_dvd_pow (29 : ℤ) (min_le_left _ _)) h1
      have hd2 : (29 : ℤ) ^ e ∣ ((m * z ^ 2 - 1) * (z - 1) ^ 5) := by
        have h2a : (29 : ℤ) ^ (2 * b) ∣ (m * z ^ 2 - 1) := by
          have h1 : m * z ^ 2 - 1 = 169 * ((29 : ℤ) ^ b) ^ 2 := by linarith only [hrow]
          rw [h1, ← pow_mul, mul_comm b 2]
          exact dvd_mul_of_dvd_right (dvd_refl _) 169
        have h2b : (29 : ℤ) ^ (5 * k) ∣ (z - 1) ^ 5 := by
          rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd 5
        have h2c : (29 : ℤ) ^ (2 * b + 5 * k) ∣ ((m * z ^ 2 - 1) * (z - 1) ^ 5) := by
          rw [pow_add]; exact mul_dvd_mul h2a h2b
        exact dvd_trans (pow_dvd_pow (29 : ℤ) (le_trans (min_le_right _ _) (min_le_left _ _))) h2c
      have hd3 : (29 : ℤ) ^ e ∣ (m * z ^ 2 - 1) ^ 2 := by
        have h3a : (29 : ℤ) ^ (4 * b) ∣ (m * z ^ 2 - 1) ^ 2 := by
          have h1 : (m * z ^ 2 - 1) ^ 2 = 169 ^ 2 * (29 : ℤ) ^ (4 * b) := by
            have hsub : m * z ^ 2 - 1 = 169 * ((29 : ℤ) ^ b) ^ 2 := by linarith only [hrow]
            rw [hsub, mul_pow, ← pow_mul, ← pow_mul]
            congr 2; ring
          rw [h1]
          exact dvd_mul_of_dvd_right (dvd_refl _) _
        exact dvd_trans (pow_dvd_pow (29 : ℤ) (le_trans (min_le_right _ _) (min_le_right _ _))) h3a
      have hd_prod : (29 : ℤ) ^ e ∣ (z ^ 12 * P1 z m) := by
        rw [P1_taylor_identity]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_left hd2 _))
                      (dvd_mul_of_dvd_left hd3 _)
      have hcop_e : Nat.Coprime (29 ^ e) (Z ^ 12) := (hcop_nat.pow_left e).pow_right 12
      have hd_nat : 29 ^ e ∣ (P1 z m).natAbs := by
        have h1 : 29 ^ e ∣ (Z ^ 12 * (P1 z m).natAbs) := by
          have : ((29 ^ e : ℕ) : ℤ) ∣ (z ^ 12 * P1 z m) := by simpa using hd_prod
          have h2 := Int.natCast_dvd.mp this
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
        exact hcop_e.dvd_of_dvd_mul_left h1
      have hm_even : Even m := ⟨m / 2, by omega⟩
      have hP1_pos : 0 < (P1 z m).natAbs := Int.natAbs_pos.mpr (P1_odd_nonzero z m hz_odd hm_even)
      have he_le : 29 ^ e ≤ (P1 z m).natAbs := Nat.le_of_dvd hP1_pos hd_nat
      -- Eliminate the three branches of `e = min (13*k) (min (2*b + 5*k) (4*b))`:
      rcases le_total (13 * k) (min (2 * b + 5 * k) (4 * b)) with h13 | h13
      · have heq : e = 13 * k := min_eq_left h13
        rw [heq] at he_le
        have ht13 : t ^ 13 ≤ (P1 z m).natAbs := by simpa [t, pow_mul, mul_comm] using he_le
        have hpow13 : (t ^ 17) ^ 13 < (170 ^ 17 * x ^ 4) ^ 13 := by
          calc (t ^ 17) ^ 13 = (t ^ 13) ^ 17 := by ring
            _ ≤ (P1 z m).natAbs ^ 17 := Nat.pow_le_pow_left ht13 17
            _ ≤ C1_const ^ 17 * x ^ 52 := hP1_nat
            _ < (170 ^ 13) ^ 17 * x ^ 52 :=
                Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hc.1 (by norm_num)) (by positivity)
            _ = (170 ^ 17 * x ^ 4) ^ 13 := by ring
        by_contra hge
        have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 13
        omega
      · have heq1 : e = min (2 * b + 5 * k) (4 * b) := min_eq_right h13
        rcases le_total (2 * b + 5 * k) (4 * b) with h25 | h25
        · have heq : e = 2 * b + 5 * k := by rw [heq1, min_eq_left h25]
          rw [heq] at he_le
          have hxt : x ^ 2 * t ^ 5 ≤ (P1 z m).natAbs := by
            simpa [x, t, pow_add, pow_mul, mul_comm] using he_le
          have hxt17 : x ^ 34 * t ^ 85 ≤ C1_const ^ 17 * x ^ 52 := by
            calc x ^ 34 * t ^ 85 = (x ^ 2 * t ^ 5) ^ 17 := by ring
              _ ≤ (P1 z m).natAbs ^ 17 := Nat.pow_le_pow_left hxt 17
              _ ≤ C1_const ^ 17 * x ^ 52 := hP1_nat
          have ht85 : t ^ 85 ≤ C1_const ^ 17 * x ^ 18 := by
            have : t ^ 85 * x ^ 34 ≤ (C1_const ^ 17 * x ^ 18) * x ^ 34 := by
              calc t ^ 85 * x ^ 34 = x ^ 34 * t ^ 85 := by ring
                _ ≤ C1_const ^ 17 * x ^ 52 := hxt17
                _ = (C1_const ^ 17 * x ^ 18) * x ^ 34 := by ring
            exact Nat.le_of_mul_le_mul_right this (by positivity)
          have hpow5 : (t ^ 17) ^ 5 < (170 ^ 17 * x ^ 4) ^ 5 := by
            have hx2_ge : (29 ^ 227) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx_ge 2
            have hc5 : C1_const ^ 17 < (170 ^ 5) ^ 17 * x ^ 2 :=
              lt_of_lt_of_le hc.2.2.2.2.1 (Nat.mul_le_mul_left _ hx2_ge)
            calc (t ^ 17) ^ 5 = t ^ 85 := by ring
              _ ≤ C1_const ^ 17 * x ^ 18 := ht85
              _ < ((170 ^ 5) ^ 17 * x ^ 2) * x ^ 18 :=
                  Nat.mul_lt_mul_of_pos_right hc5 (by positivity)
              _ = (170 ^ 17 * x ^ 4) ^ 5 := by ring
          by_contra hge
          have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 5
          omega
        · have heq : e = 4 * b := by rw [heq1, min_eq_right h25]
          rw [heq] at he_le
          have hx4_le : x ^ 4 ≤ (P1 z m).natAbs := by simpa [x, pow_mul, mul_comm] using he_le
          have hx68 : x ^ 68 ≤ C1_const ^ 17 * x ^ 52 := by
            calc x ^ 68 = (x ^ 4) ^ 17 := by ring
              _ ≤ (P1 z m).natAbs ^ 17 := Nat.pow_le_pow_left hx4_le 17
              _ ≤ C1_const ^ 17 * x ^ 52 := hP1_nat
          have hx16 : x ^ 16 ≤ C1_const ^ 17 := by
            have : x ^ 16 * x ^ 52 ≤ C1_const ^ 17 * x ^ 52 := by
              calc x ^ 16 * x ^ 52 = x ^ 68 := by ring
                _ ≤ C1_const ^ 17 * x ^ 52 := hx68
            exact Nat.le_of_mul_le_mul_right this (by positivity)
          have hx16_ge : (29 ^ 227) ^ 16 ≤ x ^ 16 := Nat.pow_le_pow_left hx_ge 16
          omega

private theorem depth_of_power_bound {b k : ℕ}
    (h : (29 ^ k) ^ 17 < 170 ^ 17 * (29 ^ b) ^ 4) : 17 * k ≤ 4 * b + 25 := by
  have hpow : 29 ^ (k * 17) < 29 ^ (26 + b * 4) := calc
    29 ^ (k * 17) = (29 ^ k) ^ 17 := by rw [pow_mul]
    _ < 170 ^ 17 * (29 ^ b) ^ 4 := h
    _ < 29 ^ 26 * (29 ^ b) ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 29 ^ (26 + b * 4) := by rw [pow_add, pow_mul]
  have hexp : k * 17 < 26 + b * 4 := by
    by_contra! hge
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hge)) hpow
  omega

private theorem row_conditions {b : ℕ} (hb : 0 < b) {z m : ℤ}
    (hrow : m * z ^ 2 = 169 * ((29 : ℤ) ^ b) ^ 2 + 1) :
    Odd z ∧ ¬ (29 : ℤ) ∣ z ∧ m % 4 = 2 ∧ 2 ≤ m := by
  have h4 : (m : ZMod 4) * (z : ZMod 4) ^ 2 = 2 := by
    have h := congrArg (Int.castRingHom (ZMod 4)) hrow
    simpa [show (29 : ZMod 4) = 1 by decide, show (169 : ZMod 4) = 1 by decide, one_add_one_eq_two] using h
  have residues : ∀ a c : ZMod 4, c * a ^ 2 = 2 → (a = 1 ∨ a = 3) ∧ c = 2 := by decide
  obtain ⟨hz4, hm4⟩ := residues _ _ h4
  have hm : m % 4 = 2 := (ZMod.intCast_eq_intCast_iff' m 2 4).mp hm4
  have hz : Odd z := by
    rw [Int.odd_iff]
    rcases hz4 with h | h
    · have h' := (ZMod.intCast_eq_intCast_iff' z 1 4).mp h
      norm_num at h'
      omega
    · have h' := (ZMod.intCast_eq_intCast_iff' z 3 4).mp h
      norm_num at h'
      omega
  have hcop : ¬ (29 : ℤ) ∣ z := by
    intro hd
    have h := congrArg (Int.castRingHom (ZMod 29)) hrow
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 29).mpr hd
    simp [hz0, show (29 : ZMod 29) = 0 by decide, zero_pow hb.ne'] at h
    exact (by decide : (0 : ZMod 29) ≠ 1) h
  have hmpos : 0 < m := by
    by_contra! hnon
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hnon (sq_nonneg z)
    nlinarith [sq_nonneg ((29 : ℤ) ^ b)]
  exact ⟨hz, hcop, hm, by omega⟩

/-- For either sign, the square-divisibility and size conditions alone give the power bound. -/
theorem signed_square_power_cutoff (b k : ℕ) (hb : 227 ≤ b) (p σ : ℤ)
    (hs : σ = 1 ∨ σ = -1) (hsquare : p ^ 2 ∣ 169 * ((29 : ℤ) ^ b) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ b) ^ 3 ≤ p ^ 4) (hdepth : (29 : ℤ) ^ k ∣ p - σ) :
    (29 ^ k) ^ 17 < 170 ^ 17 * (29 ^ b) ^ 4 := by
  obtain ⟨m, hm⟩ := hsquare
  have signed (z : ℤ) (hrow : m * z ^ 2 = 169 * ((29 : ℤ) ^ b) ^ 2 + 1)
      (hz : ((29 : ℤ) ^ b) ^ 3 ≤ z ^ 4) (hd : (29 : ℤ) ^ k ∣ z - 1) :
      (29 ^ k) ^ 17 < 170 ^ 17 * (29 ^ b) ^ 4 := by
    obtain ⟨hodd, hcop, hmod, hge⟩ := row_conditions (by omega) hrow
    exact effective_cutoff b k hb z m hodd hcop hmod hge hrow
      (by simpa only [Even.pow_abs (by decide : Even 4)] using hz) hd
  rcases hs with rfl | rfl
  · exact signed p (by rw [mul_comm, ← hm]) hlarge hdepth
  · refine signed (-p) ?_ ?_ ?_
    · rw [neg_sq, mul_comm, ← hm]
    · simpa only [Even.neg_pow (by decide : Even 4)] using hlarge
    · rwa [show -p - 1 = -(p - -1) by ring, Int.dvd_neg]

/-- Every power of 29 dividing either neighbor of a large square divisor obeys the depth bound. -/
theorem signed_square_depth_cutoff (b k : ℕ) (hb : 227 ≤ b) (p σ : ℤ)
    (hs : σ = 1 ∨ σ = -1) (hsquare : p ^ 2 ∣ 169 * ((29 : ℤ) ^ b) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ b) ^ 3 ≤ p ^ 4) (hdepth : (29 : ℤ) ^ k ∣ p - σ) :
    17 * k ≤ 4 * b + 25 :=
  depth_of_power_bound (signed_square_power_cutoff b k hb p σ hs hsquare hlarge hdepth)

/-- The same integer depth bound holds for the cofactor minus one. -/
theorem cofactor_depth_cutoff (b k : ℕ) (hb : 227 ≤ b) (D Y : ℤ)
    (hrow : D * Y ^ 2 = 169 * ((29 : ℤ) ^ b) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ b) ^ 3 ≤ Y ^ 4) (hdepth : (29 : ℤ) ^ k ∣ D - 1) :
    17 * k ≤ 4 * b + 25 := by
  let e := min k (2 * b)
  have heD : (29 : ℤ) ^ e ∣ D - 1 := (pow_dvd_pow _ (min_le_left _ _)).trans hdepth
  have hex : (29 : ℤ) ^ e ∣ ((29 : ℤ) ^ b) ^ 2 := by
    rw [← pow_mul, mul_comm b 2]
    exact pow_dvd_pow _ (min_le_right _ _)
  have heY : (29 : ℤ) ^ e ∣ Y ^ 2 - 1 := by
    rw [show Y ^ 2 - 1 = 169 * ((29 : ℤ) ^ b) ^ 2 - (D - 1) * Y ^ 2 by
      linear_combination hrow]
    exact dvd_sub (dvd_mul_of_dvd_right hex _) (dvd_mul_of_dvd_left heD _)
  have hsquare : Y ^ 2 ∣ 169 * ((29 : ℤ) ^ b) ^ 2 + 1 := ⟨D, by rw [← hrow, mul_comm]⟩
  have hcut : 17 * e ≤ 4 * b + 25 := by
    rcases MovingPrimeQuarter.signed_divisor_of_square_sub_one Y e heY with h | h
    · exact signed_square_depth_cutoff b e hb Y 1 (Or.inl rfl) hsquare hlarge h
    · exact signed_square_depth_cutoff b e hb Y (-1) (Or.inr rfl) hsquare hlarge (by simpa using h)
  dsimp [e] at hcut
  omega

end BenchmarkFourSeventeenths

#print axioms BenchmarkFourSeventeenths.P1_taylor_identity
#print axioms BenchmarkFourSeventeenths.P2_taylor_identity
#print axioms BenchmarkFourSeventeenths.effective_cutoff
#print axioms BenchmarkFourSeventeenths.signed_square_power_cutoff
#print axioms BenchmarkFourSeventeenths.signed_square_depth_cutoff
#print axioms BenchmarkFourSeventeenths.cofactor_depth_cutoff
