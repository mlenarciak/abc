import Mathlib.Tactic

/-!
# Congruences for prime-square hits on the benchmark

These are the signed third-digit congruence and the integer polynomial
identities used in the subspace argument. The subspace theorem is invoked
in the written proof.
-/

namespace PrimeSquareRelations

/-- The alternating geometric series is ordered by ascending powers of A. -/
theorem geometric_series_linear_form (k : ℕ) (m0 Q A N d y0 : ℤ)
    (hQ : m0 * Q = A + 1) (hcong : N - d = y0 * Q) :
    y0 * A ^ k -
      ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (k - 1 - j) * (m0 * N * A ^ j - m0 * d * A ^ j) =
      (-1 : ℤ) ^ k * y0 := by
  have hdiff : m0 * N - m0 * d = (A + 1) * y0 := by
    calc m0 * N - m0 * d = m0 * (N - d) := by ring
      _ = m0 * (y0 * Q) := by rw [hcong]
      _ = (m0 * Q) * y0 := by ring
      _ = (A + 1) * y0 := by rw [hQ]
  have hsum : (A + 1) * ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (k - 1 - j) * A ^ j =
      A ^ k - (-1 : ℤ) ^ k := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hre : ∀ j ∈ Finset.range n,
          (-1 : ℤ) ^ (n + 1 - 1 - j) * A ^ j = -((-1 : ℤ) ^ (n - 1 - j) * A ^ j) := by
        intro j hj
        have hlt : j < n := Finset.mem_range.mp hj
        have hexp : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [Finset.sum_congr rfl hre, Finset.sum_neg_distrib]
      have hlast : n + 1 - 1 - n = 0 := by omega
      rw [hlast, pow_zero, one_mul]
      linear_combination -ih
  have hrewrite :
      ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (k - 1 - j) * (m0 * N * A ^ j - m0 * d * A ^ j) =
        ((A + 1) * ∑ j ∈ Finset.range k, (-1 : ℤ) ^ (k - 1 - j) * A ^ j) * y0 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    calc (-1 : ℤ) ^ (k - 1 - j) * (m0 * N * A ^ j - m0 * d * A ^ j)
        = (-1 : ℤ) ^ (k - 1 - j) * (m0 * N - m0 * d) * A ^ j := by ring
      _ = (-1 : ℤ) ^ (k - 1 - j) * ((A + 1) * y0) * A ^ j := by rw [hdiff]
      _ = (A + 1) * ((-1 : ℤ) ^ (k - 1 - j) * A ^ j) * y0 := by ring
  rw [hrewrite, hsum]
  ring

/-- A nonzero rational hyperplane gives at least one nonzero polynomial. -/
theorem poly_degeneracy_nonvanishing (k : ℕ) (c0 : ℤ) (Pplus Pminus : Polynomial ℤ)
    (hQplus : Polynomial.C c0 * Polynomial.X ^ k + (Polynomial.X + 1) * Pplus = 0)
    (hQminus : Polynomial.C (-c0) * Polynomial.X ^ k + (Polynomial.X + 1) * Pminus = 0) :
    c0 = 0 ∧ Pplus = 0 ∧ Pminus = 0 := by
  have heval := congrArg (Polynomial.eval (-1 : ℤ)) hQplus
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at heval
  have hneg : (-1 : ℤ) + 1 = 0 := by ring
  rw [hneg, zero_mul, add_zero] at heval
  have hpow_ne : (-1 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hc0 : c0 = 0 := (mul_eq_zero.mp heval).resolve_right hpow_ne
  subst hc0
  simp only [map_zero, zero_mul, zero_add, neg_zero] at hQplus hQminus
  have hX1_ne : (Polynomial.X + 1 : Polynomial ℤ) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℤ)) h
    simp at this
  exact ⟨rfl, (mul_eq_zero.mp hQplus).resolve_left hX1_ne,
              (mul_eq_zero.mp hQminus).resolve_left hX1_ne⟩

/-- Second-order binomial expansion, with the factor two cleared. -/
lemma two_mul_one_add_mul_pow_mod (p q : ℤ) (k : ℕ) :
    p ^ 3 ∣ (2 * (1 + p * q) ^ k - (2 + 2 * (k : ℤ) * p * q + (k : ℤ) * ((k : ℤ) - 1) * p ^ 2 * q ^ 2)) := by
  induction k with
  | zero =>
    simp
  | succ n ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨r + r * p * q + (n : ℤ) * ((n : ℤ) - 1) * q ^ 3, ?_⟩
    push_cast
    have hstep : 2 * (1 + p * q) ^ (n + 1) = (2 * (1 + p * q) ^ n) * (1 + p * q) := by ring
    have hprev : 2 * (1 + p * q) ^ n =
        (2 + 2 * (n : ℤ) * p * q + (n : ℤ) * ((n : ℤ) - 1) * p ^ 2 * q ^ 2) + p ^ 3 * r := by
      linarith
    rw [hstep, hprev]
    ring


/-- The next base-p digit of the square hit is fixed by the lifted Fermat quotients. -/
theorem third_digit_fermat_identity (p : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (b : ℕ) (c m Qc Q29 L : ℤ)
    (hsq : 1 - m * (p : ℤ) ^ 2 = -(c * (29 : ℤ) ^ b) ^ 2)
    (hQc : c ^ (p - 1) = 1 + (p : ℤ) * Qc)
    (hQ29 : (29 : ℤ) ^ (p - 1) = 1 + (p : ℤ) * Q29)
    (hL : Qc + (b : ℤ) * Q29 = (p : ℤ) * L) :
    (p : ℤ) ∣ (m - (2 * L - (b : ℤ) * ((b : ℤ) + 1) * Q29 ^ 2)) := by
  have hp_ge3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have hp_even : Even (p - 1) := by
    have hodd : Odd p := hp.odd_of_ne_two hp_odd
    rcases hodd with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  -- Step 1: `(1 - m * p^2)^(p - 1) ≡ 1 + m * p^2 (mod p^3)`
  have hlhs : (p : ℤ) ^ 3 ∣ ((1 - m * (p : ℤ) ^ 2) ^ (p - 1) - (1 + m * (p : ℤ) ^ 2)) := by
    have hbase := two_mul_one_add_mul_pow_mod (p : ℤ) (-m * (p : ℤ)) (p - 1)
    -- Simpler directly via binomial induction on `(1 + t * p^2)^k ≡ 1 + k * t * p^2 (mod p^3)`:
    have hpow : ∀ k : ℕ, (p : ℤ) ^ 3 ∣ ((1 - m * (p : ℤ) ^ 2) ^ k - (1 - (k : ℤ) * m * (p : ℤ) ^ 2)) := by
      intro k
      induction k with
      | zero => simp
      | succ n ihn =>
        rcases ihn with ⟨s, hs⟩
        refine ⟨s - s * m * (p : ℤ) ^ 2 + (n : ℤ) * m ^ 2 * (p : ℤ), ?_⟩
        push_cast
        have h1 : (1 - m * (p : ℤ) ^ 2) ^ (n + 1) = (1 - m * (p : ℤ) ^ 2) ^ n * (1 - m * (p : ℤ) ^ 2) := by ring
        have h2 : (1 - m * (p : ℤ) ^ 2) ^ n = (1 - (n : ℤ) * m * (p : ℤ) ^ 2) + (p : ℤ) ^ 3 * s := by linarith
        rw [h1, h2]
        ring
    rcases hpow (p - 1) with ⟨s, hs⟩
    refine ⟨s - m, ?_⟩
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [hp1] at hs
    linarith
  -- Step 2: `(-(c * 29^b)^2)^(p - 1) = (c^(p-1))^2 * (29^(p-1))^(2b)`
  have hpow_eq : (-(c * (29 : ℤ) ^ b) ^ 2) ^ (p - 1) =
      (1 + (p : ℤ) * Qc) ^ 2 * (1 + (p : ℤ) * Q29) ^ (2 * b) := by
    have hneg : (-1 : ℤ) ^ (p - 1) = 1 := Even.neg_one_pow hp_even
    rw [← hQc, ← hQ29]
    calc (-(c * (29 : ℤ) ^ b) ^ 2) ^ (p - 1)
        = (-1 : ℤ) ^ (p - 1) * ((c ^ 2) ^ (p - 1) * (((29 : ℤ) ^ b) ^ 2) ^ (p - 1)) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow]
      _ = (c ^ (p - 1)) ^ 2 * ((29 : ℤ) ^ (p - 1)) ^ (2 * b) := by
          rw [hneg, one_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2 <;> ring
  -- Step 3: Expand `2 * (1 + p Qc)^2 * (1 + p Q29)^(2b) mod p^3`
  rcases two_mul_one_add_mul_pow_mod (p : ℤ) Q29 (2 * b) with ⟨r, hr⟩
  have hB : 2 * (1 + (p : ℤ) * Q29) ^ (2 * b) =
      (2 + 2 * (2 * (b : ℤ)) * (p : ℤ) * Q29 +
        (2 * (b : ℤ)) * ((2 * (b : ℤ)) - 1) * (p : ℤ) ^ 2 * Q29 ^ 2) + (p : ℤ) ^ 3 * r := by
    push_cast at hr
    linarith
  rcases hlhs with ⟨s, hs⟩
  have hLHS2 : 2 * ((1 - m * (p : ℤ) ^ 2) ^ (p - 1)) = 2 + 2 * m * (p : ℤ) ^ 2 + 2 * (p : ℤ) ^ 3 * s := by
    linarith
  have hEQ : 2 * ((1 - m * (p : ℤ) ^ 2) ^ (p - 1)) =
      (1 + (p : ℤ) * Qc) ^ 2 * (2 * (1 + (p : ℤ) * Q29) ^ (2 * b)) := by
    rw [hsq, hpow_eq]; ring
  rw [hLHS2, hB] at hEQ
  -- Substitute `Qc = p * L - b * Q29` into `hEQ` to extract `p^3 ∣ 2 * p^2 * (m - (2L - b(b+1)Q29^2))`!
  have hQc_sub : Qc = (p : ℤ) * L - (b : ℤ) * Q29 := by linarith
  rw [hQc_sub] at hEQ
  have hdiv_p3 : (p : ℤ) ^ 3 ∣ (2 * (p : ℤ) ^ 2 * (m - (2 * L - (b : ℤ) * ((b : ℤ) + 1) * Q29 ^ 2))) := by
    refine ⟨r - 2 * s + 2 * (p : ℤ) * ((p : ℤ) * L - (b : ℤ) * Q29) * r +
            (p : ℤ) ^ 2 * ((p : ℤ) * L - (b : ℤ) * Q29) ^ 2 * r +
            2 * (p : ℤ) * L ^ 2 + 4 * (b : ℤ) * L * Q29 +
            4 * (b : ℤ) * ((p : ℤ) * L - (b : ℤ) * Q29) ^ 2 * Q29 +
            4 * (b : ℤ) * (2 * (b : ℤ) - 1) * ((p : ℤ) * L - (b : ℤ) * Q29) * Q29 ^ 2 +
            2 * (p : ℤ) * (b : ℤ) * (2 * (b : ℤ) - 1) * ((p : ℤ) * L - (b : ℤ) * Q29) ^ 2 * Q29 ^ 2, ?_⟩
    linear_combination hEQ
  -- Cancel `p^2` (nonzero) and `2` (coprime to odd prime `p`)!
  have hp_pos : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv_p : (p : ℤ) ∣ (2 * (m - (2 * L - (b : ℤ) * ((b : ℤ) + 1) * Q29 ^ 2))) := by
    rcases hdiv_p3 with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have h2 : (p : ℤ) ^ 2 * (2 * (m - (2 * L - (b : ℤ) * ((b : ℤ) + 1) * Q29 ^ 2))) = (p : ℤ) ^ 2 * ((p : ℤ) * t) := by
      linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hp_pos) h2
  have hcop : IsCoprime (p : ℤ) 2 := by
    have hnat : Nat.Coprime p 2 := (hp.coprime_iff_not_dvd).mpr (by
      intro h2
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      exact hp_odd this)
    exact_mod_cast hnat
  exact hcop.dvd_of_dvd_mul_left hdiv_p


end PrimeSquareRelations

#print axioms PrimeSquareRelations.geometric_series_linear_form
#print axioms PrimeSquareRelations.poly_degeneracy_nonvanishing
#print axioms PrimeSquareRelations.third_digit_fermat_identity
