import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Effective bounds on Gaussian factors of a benchmark square divisor

Neon's Gaussian Padé polynomial gives a uniform bound on the 29-part of the
norm of a prime above a square hit shifted by any of the four Gaussian units.
The integer-coordinate results give a separate bound for its axis and diagonal
products. The subspace argument for lower bounds on prime-to-S parts is in
the accompanying proof note.
-/

open Zsqrtd

namespace GaussianPade

/-! ### Elementary `ℤ` and `GaussianInt` Helpers -/

private lemma int_sq_mod4 (t : ℤ) : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
  set q : ℤ := t / 2
  have hrem : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hrem with h | h
  · have ht : t = 2 * q := by omega
    have hsq : t ^ 2 = 4 * q ^ 2 := by rw [ht]; ring
    left; omega
  · have ht : t = 2 * q + 1 := by omega
    have hsq : t ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [ht]; ring
    right; omega

private lemma pow29_odd_int (n : ℕ) : (29 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

private lemma int_le_abs_of_dvd {a b : ℤ} (ha : 0 < a) (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  rcases hd with ⟨q, hq⟩
  have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hb hq
  have hq1 : 1 ≤ |q| := Int.one_le_abs hq_ne
  rw [hq, abs_mul, abs_of_pos ha]
  nlinarith

private lemma gnorm_eq (w : GaussianInt) : w.norm = w.re ^ 2 + w.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

private lemma gnorm_pow (w : GaussianInt) (n : ℕ) : (w ^ n).norm = w.norm ^ n := by
  induction n with
  | zero => simp [Zsqrtd.norm_def]
  | succ k ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

private lemma gnorm_neg (w : GaussianInt) : (-w).norm = w.norm := by
  rw [gnorm_eq, gnorm_eq]
  change (-w.re) ^ 2 + (-w.im) ^ 2 = w.re ^ 2 + w.im ^ 2
  ring

private lemma gnorm_natCast_real (w : GaussianInt) :
    ((w.norm.natAbs : ℕ) : ℝ) = (w.norm : ℝ) := by
  rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]

private lemma natCast_pow_gaussian (c : ℕ) (n : ℕ) :
    ((c : GaussianInt) ^ n) = ⟨(c : ℤ) ^ n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext
    · change (c : ℤ) ^ k * (c : ℤ) + (-1) * 0 * 0 = _; ring
    · change (c : ℤ) ^ k * 0 + 0 * (c : ℤ) = 0; ring

private lemma zmod2_cast_of_emod (a : ℤ) (r : ℤ) (h : a % 2 = r) :
    (a : ZMod 2) = (r : ZMod 2) := by
  have hq : a = 2 * (a / 2) + r := by omega
  rw [hq]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]; ring

/-! ### Part I — Exact Linear Mod-`p²` Identities & Effective `x^(1/4)` Bounds -/

/-- 1. Exact linear mod-`p²` congruences and cofactor identities from
`(A + i B)(r + i s)² = N + i` (`p = r² + s²`, `m = A² + B²`). -/
theorem gaussian_cofactor_identities (N p r s A B m : ℤ)
    (hp : p = r ^ 2 + s ^ 2) (hm : m = A ^ 2 + B ^ 2)
    (hre : A * (r ^ 2 - s ^ 2) - 2 * B * r * s = N)
    (him : B * (r ^ 2 - s ^ 2) + 2 * A * r * s = 1) :
    m * p ^ 2 = N ^ 2 + 1 ∧
    (r ^ 2 - s ^ 2) - 2 * N * r * s = B * p ^ 2 ∧
    2 * r * s + N * (r ^ 2 - s ^ 2) = A * p ^ 2 ∧
    m * (r ^ 2 - s ^ 2) = A * N + B ∧
    2 * m * r * s = A - B * N ∧
    IsCoprime A B ∧
    IsCoprime (r ^ 2 - s ^ 2) (2 * r * s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · subst hp hm hre
    linear_combination (B * (r ^ 2 - s ^ 2) + 2 * A * r * s + 1) * him
  · subst hp hre
    linear_combination -(r ^ 2 - s ^ 2) * him
  · subst hp hre
    linear_combination -(2 * r * s) * him
  · subst hm hre
    linear_combination B * him
  · subst hm hre
    linear_combination A * him
  · refine ⟨2 * r * s, r ^ 2 - s ^ 2, ?_⟩
    linear_combination him
  · refine ⟨B, A, ?_⟩
    linear_combination him

/-- 2. Whenever `N` and `p` are odd and `m p² = N² + 1`, we have `m ≡ 2 (mod 4)`,
so `m = A² + B²` forces `A ≠ 0` and `B ≠ 0`. -/
theorem gaussian_cofactor_ne_zero (N p A B m : ℤ)
    (hNodd : N % 2 = 1) (hpodd : p % 2 = 1)
    (hm : m = A ^ 2 + B ^ 2) (hmp : m * p ^ 2 = N ^ 2 + 1) :
    m % 4 = 2 ∧ A ≠ 0 ∧ B ≠ 0 := by
  have hNsq : (N ^ 2 + 1) % 4 = 2 := by
    set qN : ℤ := N / 2
    have hq : N = 2 * qN + 1 := by omega
    have h4 : N ^ 2 + 1 = 4 * (qN ^ 2 + qN) + 2 := by rw [hq]; ring
    omega
  have hpsq : p ^ 2 % 4 = 1 := by
    set qp : ℤ := p / 2
    have hq : p = 2 * qp + 1 := by omega
    have h4 : p ^ 2 = 4 * (qp ^ 2 + qp) + 1 := by rw [hq]; ring
    omega
  have hm4 : m % 4 = 2 := by
    have h1 : (m * p ^ 2) % 4 = ((m % 4) * (p ^ 2 % 4)) % 4 := Int.mul_emod m (p ^ 2) 4
    rw [hmp, hNsq, hpsq, mul_one] at h1
    omega
  have hA_ne : A ≠ 0 := by
    intro h0
    have hB : B ^ 2 = m := by rw [h0] at hm; linarith
    have hmod := int_sq_mod4 B
    rw [hB] at hmod; omega
  have hB_ne : B ≠ 0 := by
    intro h0
    have hA : A ^ 2 = m := by rw [h0] at hm; linarith
    have hmod := int_sq_mod4 A
    rw [hA] at hmod; omega
  exact ⟨hm4, hA_ne, hB_ne⟩

/-- 3. Completely effective pure-integer quarter bounds on `29^(v₂₉(r s))` and `29^(v₂₉(r² - s²))`
for ALL `b ≥ 1`, `x = 29^b`, `N = 13 x`, `p = r² + s²` odd, `(A + i B)(r + i s)² = N + i`, and
`p⁴ ≥ x³`:
- `29^k ∣ r s  →  k ≤ b ∧ 29^k ∣ A ∧ (29^k)^4 < 170^2 * x` (`29^k < 14 x^(1/4)`),
- `29^k ∣ (r² - s²)  →  k ≤ b ∧ 29^k ∣ B ∧ (29^k)^4 < 170^2 * x` (`29^k < 14 x^(1/4)`),
- `¬ (29 ∣ r * s ∧ 29 ∣ r ^ 2 - s ^ 2)` (at most one of `r, s, r - s, r + s` is divisible by `29`). -/
theorem effective_rs_and_diff_quarter_bound (b : ℕ) (hb : 1 ≤ b)
    (p r s A B m : ℤ) (hp : p = r ^ 2 + s ^ 2) (hpodd : p % 2 = 1)
    (hm : m = A ^ 2 + B ^ 2)
    (hre : A * (r ^ 2 - s ^ 2) - 2 * B * r * s = 13 * (29 : ℤ) ^ b)
    (him : B * (r ^ 2 - s ^ 2) + 2 * A * r * s = 1)
    (hlarge : ((29 : ℤ) ^ b) ^ 3 ≤ p ^ 4) :
    (∀ k : ℕ, (29 : ℤ) ^ k ∣ r * s →
      k ≤ b ∧ (29 : ℤ) ^ k ∣ A ∧ ((29 : ℤ) ^ k) ^ 4 < 170 ^ 2 * (29 : ℤ) ^ b) ∧
    (∀ k : ℕ, (29 : ℤ) ^ k ∣ (r ^ 2 - s ^ 2) →
      k ≤ b ∧ (29 : ℤ) ^ k ∣ B ∧ ((29 : ℤ) ^ k) ^ 4 < 170 ^ 2 * (29 : ℤ) ^ b) ∧
    ¬ ((29 : ℤ) ∣ r * s ∧ (29 : ℤ) ∣ (r ^ 2 - s ^ 2)) := by
  set x : ℤ := (29 : ℤ) ^ b
  have hx_pos : 0 < x := pow_pos (by norm_num) b
  have hx_ge : 29 ≤ x := by
    have : (29 : ℤ) ^ 1 ≤ (29 : ℤ) ^ b := pow_le_pow_right₀ (by norm_num) hb
    simpa [x] using this
  have hNodd : (13 * x) % 2 = 1 := by
    rw [Int.mul_emod, pow29_odd_int b]; norm_num
  obtain ⟨hmp, _, _, hm_diff, hm_prod, _, hcop_rs⟩ :=
    gaussian_cofactor_identities (13 * x) p r s A B m hp hm hre him
  obtain ⟨hm4, hA_ne, hB_ne⟩ := gaussian_cofactor_ne_zero (13 * x) p A B m hNodd hpodd hm hmp
  have hp_pos : 0 < p := by
    have hp_ge : 0 ≤ p := by rw [hp]; positivity
    have hp_ne : p ≠ 0 := by intro h0; rw [h0] at hpodd; omega
    omega
  have hm_ge2 : 2 ≤ m := by
    have hm_nonneg : 0 ≤ m := by rw [hm]; positivity
    omega
  have hp_lt_10x : p < 10 * x := by
    have h1 : 2 * p ^ 2 ≤ m * p ^ 2 := by nlinarith only [hm_ge2, sq_nonneg p]
    have h2 : (13 * x) ^ 2 + 1 < 2 * (10 * x) ^ 2 := by nlinarith only [hx_ge]
    nlinarith only [h1, h2, hmp, hp_pos, hx_pos]
  have hm_sq_lt : m ^ 2 < 170 ^ 2 * x := by
    have h1 : m * p ^ 2 < 170 * x ^ 2 := by rw [hmp]; nlinarith only [hx_ge]
    have h2 : (m * p ^ 2) ^ 2 < (170 * x ^ 2) ^ 2 :=
      pow_lt_pow_left₀ h1 (by nlinarith only [hm_ge2, sq_nonneg p]) (by norm_num : 2 ≠ 0)
    have h3 : m ^ 2 * x ^ 3 ≤ m ^ 2 * p ^ 4 :=
      mul_le_mul_of_nonneg_left hlarge (sq_nonneg m)
    have h5 : m ^ 2 * x ^ 3 < 170 ^ 2 * x * x ^ 3 := by
      calc m ^ 2 * x ^ 3 ≤ m ^ 2 * p ^ 4 := h3
        _ = (m * p ^ 2) ^ 2 := by ring
        _ < (170 * x ^ 2) ^ 2 := h2
        _ = 170 ^ 2 * x * x ^ 3 := by ring
    have hx3_pos : 0 < x ^ 3 := pow_pos hx_pos 3
    nlinarith only [h5, hx3_pos]
  have hp_gt1 : 1 < p := by
    by_contra hle
    have hp1 : p = 1 := by omega
    rw [hp1] at hlarge
    have hx3 : 29 ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge 3
    linarith only [hlarge, hx3]
  have hrs_ne : r * s ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with hr0 | hs0
    · have him' : (-B) * s ^ 2 = 1 := by rw [hr0] at him; linarith only [him]
      have hs2_dvd : s ^ 2 ∣ 1 := ⟨-B, by linarith only [him']⟩
      have hs2_eq : s ^ 2 = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hs2_dvd) with h | h
        · exact h
        · nlinarith only [h, sq_nonneg s]
      have hp1 : p = 1 := by rw [hp, hr0, hs2_eq]; norm_num
      linarith only [hp_gt1, hp1]
    · have him' : B * r ^ 2 = 1 := by rw [hs0] at him; linarith only [him]
      have hr2_dvd : r ^ 2 ∣ 1 := ⟨B, by linarith only [him']⟩
      have hr2_eq : r ^ 2 = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hr2_dvd) with h | h
        · exact h
        · nlinarith only [h, sq_nonneg r]
      have hp1 : p = 1 := by rw [hp, hs0, hr2_eq]; norm_num
      linarith only [hp_gt1, hp1]
  have hdiff_ne : r ^ 2 - s ^ 2 ≠ 0 := by
    intro h0
    have : 2 * r ^ 2 = p := by linarith only [h0, hp]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hle_abs : (29 : ℤ) ^ k ≤ |r * s| := int_le_abs_of_dvd (by positivity) hrs_ne hk
    have h2rs_le : 2 * |r * s| ≤ p := by
      rw [hp]
      rcases abs_cases (r * s) with ⟨h1, _⟩ | ⟨h1, _⟩
      · nlinarith only [h1, sq_nonneg (r - s)]
      · nlinarith only [h1, sq_nonneg (r + s)]
    have hkb : k ≤ b := by
      by_contra hgt
      have hge : b + 1 ≤ k := by omega
      have hpow : (29 : ℤ) ^ (b + 1) ≤ (29 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hge
      rw [pow_succ] at hpow
      change x * 29 ≤ (29 : ℤ) ^ k at hpow
      linarith only [hpow, hle_abs, h2rs_le, hp_lt_10x, hx_pos]
    have h29_x : (29 : ℤ) ^ k ∣ x := pow_dvd_pow (29 : ℤ) hkb
    have h29_A : (29 : ℤ) ^ k ∣ A := by
      have hA_eq : A = 2 * m * (r * s) + B * (13 * x) := by linarith only [hm_prod]
      rw [hA_eq]
      exact dvd_add (dvd_mul_of_dvd_right hk (2 * m))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h29_x 13) B)
    have hpow_le_A : (29 : ℤ) ^ k ≤ |A| := int_le_abs_of_dvd (by positivity) hA_ne h29_A
    have hAsq_lt : A ^ 2 < m := by
      have hBpos : 0 < B ^ 2 := sq_pos_of_ne_zero hB_ne
      linarith only [hm, hBpos]
    have hpow2_lt : ((29 : ℤ) ^ k) ^ 2 < m := by
      have h1 : ((29 : ℤ) ^ k) ^ 2 ≤ |A| ^ 2 := pow_le_pow_left₀ (by positivity) hpow_le_A 2
      rw [sq_abs] at h1
      linarith only [h1, hAsq_lt]
    have hpow4_lt : ((29 : ℤ) ^ k) ^ 4 < 170 ^ 2 * x := by
      have h1 : (((29 : ℤ) ^ k) ^ 2) ^ 2 < m ^ 2 := by
        nlinarith only [hpow2_lt, sq_nonneg ((29 : ℤ) ^ k)]
      calc ((29 : ℤ) ^ k) ^ 4 = (((29 : ℤ) ^ k) ^ 2) ^ 2 := by ring
        _ < m ^ 2 := h1
        _ < 170 ^ 2 * x := hm_sq_lt
    exact ⟨hkb, h29_A, hpow4_lt⟩
  · intro k hk
    have hle_abs : (29 : ℤ) ^ k ≤ |r ^ 2 - s ^ 2| :=
      int_le_abs_of_dvd (by positivity) hdiff_ne hk
    have hdiff_le : |r ^ 2 - s ^ 2| ≤ p := by
      rw [hp]
      rcases abs_cases (r ^ 2 - s ^ 2) with ⟨h1, _⟩ | ⟨h1, _⟩
      · nlinarith only [h1, sq_nonneg s]
      · nlinarith only [h1, sq_nonneg r]
    have hkb : k ≤ b := by
      by_contra hgt
      have hge : b + 1 ≤ k := by omega
      have hpow : (29 : ℤ) ^ (b + 1) ≤ (29 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) hge
      rw [pow_succ] at hpow
      change x * 29 ≤ (29 : ℤ) ^ k at hpow
      linarith only [hpow, hle_abs, hdiff_le, hp_lt_10x, hx_pos]
    have h29_x : (29 : ℤ) ^ k ∣ x := pow_dvd_pow (29 : ℤ) hkb
    have h29_B : (29 : ℤ) ^ k ∣ B := by
      have hB_eq : B = m * (r ^ 2 - s ^ 2) - A * (13 * x) := by linarith only [hm_diff]
      rw [hB_eq]
      exact dvd_sub (dvd_mul_of_dvd_right hk m)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h29_x 13) A)
    have hpow_le_B : (29 : ℤ) ^ k ≤ |B| := int_le_abs_of_dvd (by positivity) hB_ne h29_B
    have hBsq_lt : B ^ 2 < m := by
      have hApos : 0 < A ^ 2 := sq_pos_of_ne_zero hA_ne
      linarith only [hm, hApos]
    have hpow2_lt : ((29 : ℤ) ^ k) ^ 2 < m := by
      have h1 : ((29 : ℤ) ^ k) ^ 2 ≤ |B| ^ 2 := pow_le_pow_left₀ (by positivity) hpow_le_B 2
      rw [sq_abs] at h1
      linarith only [h1, hBsq_lt]
    have hpow4_lt : ((29 : ℤ) ^ k) ^ 4 < 170 ^ 2 * x := by
      have h1 : (((29 : ℤ) ^ k) ^ 2) ^ 2 < m ^ 2 := by
        nlinarith only [hpow2_lt, sq_nonneg ((29 : ℤ) ^ k)]
      calc ((29 : ℤ) ^ k) ^ 4 = (((29 : ℤ) ^ k) ^ 2) ^ 2 := by ring
        _ < m ^ 2 := h1
        _ < 170 ^ 2 * x := hm_sq_lt
    exact ⟨hkb, h29_B, hpow4_lt⟩
  · rintro ⟨h1, h2⟩
    have h1' : (29 : ℤ) ∣ 2 * r * s := by
      rcases h1 with ⟨q, hq⟩
      exact ⟨2 * q, by linear_combination 2 * hq⟩
    rcases hcop_rs with ⟨u, v, huv⟩
    have hd1 : (29 : ℤ) ∣ 1 := by
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right h2 u) (dvd_mul_of_dvd_right h1' v)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd1) with h | h <;> norm_num at h

/-- 4. Rotated Gaussian direction identities and effective `29`-adic upper bounds:
for EVERY odd direction `(a, c)` (`m_dir = a² + c²` odd), `U = a r + c s`, `V = a s - c r`,
we have `A_rot ≠ 0`, `B_rot ≠ 0`, and for every `k ≤ b`:
`29^k ∣ U V → (29^k)^2 < m_dir^2 * m` and `29^k ∣ (U^2 - V^2) → (29^k)^2 < m_dir^2 * m`. -/
theorem rotated_direction_29_bound (b : ℕ) (r s A B m a c : ℤ)
    (hm : m = A ^ 2 + B ^ 2) (hm4 : m % 4 = 2)
    (hre : A * (r ^ 2 - s ^ 2) - 2 * B * r * s = 13 * (29 : ℤ) ^ b)
    (him : B * (r ^ 2 - s ^ 2) + 2 * A * r * s = 1)
    (hmdir_odd : (a ^ 2 + c ^ 2) % 2 = 1) :
    let U := a * r + c * s
    let V := a * s - c * r
    let mdir := a ^ 2 + c ^ 2
    let Arot := (a ^ 2 - c ^ 2) * A - 2 * a * c * B
    let Brot := 2 * a * c * A + (a ^ 2 - c ^ 2) * B
    Arot ^ 2 + Brot ^ 2 = mdir ^ 2 * m ∧
    m * (U ^ 2 - V ^ 2) = Arot * (13 * (29 : ℤ) ^ b) + Brot ∧
    2 * m * U * V = Arot - Brot * (13 * (29 : ℤ) ^ b) ∧
    Arot ≠ 0 ∧ Brot ≠ 0 ∧
    (∀ k ≤ b, (29 : ℤ) ^ k ∣ U * V → ((29 : ℤ) ^ k) ^ 2 < mdir ^ 2 * m) ∧
    (∀ k ≤ b, (29 : ℤ) ^ k ∣ (U ^ 2 - V ^ 2) → ((29 : ℤ) ^ k) ^ 2 < mdir ^ 2 * m) := by
  dsimp only
  set U := a * r + c * s
  set V := a * s - c * r
  set mdir := a ^ 2 + c ^ 2
  set Arot := (a ^ 2 - c ^ 2) * A - 2 * a * c * B
  set Brot := 2 * a * c * A + (a ^ 2 - c ^ 2) * B
  have hnorm : Arot ^ 2 + Brot ^ 2 = mdir ^ 2 * m := by
    rw [hm]; dsimp only [Arot, Brot, mdir]; ring
  have h_eq1 : m * (U ^ 2 - V ^ 2) = Arot * (13 * (29 : ℤ) ^ b) + Brot := by
    rw [← hre, hm]
    dsimp only [U, V, Arot, Brot]
    linear_combination ((a ^ 2 - c ^ 2) * B + 2 * a * c * A) * him
  have h_eq2 : 2 * m * U * V = Arot - Brot * (13 * (29 : ℤ) ^ b) := by
    rw [← hre, hm]
    dsimp only [U, V, Arot, Brot]
    linear_combination ((a ^ 2 - c ^ 2) * A - 2 * a * c * B) * him
  have hmdir_sq4 : mdir ^ 2 % 4 = 1 := by
    set qm : ℤ := mdir / 2
    have hq : mdir = 2 * qm + 1 := by omega
    have h4 : mdir ^ 2 = 4 * (qm ^ 2 + qm) + 1 := by rw [hq]; ring
    omega
  have htot4 : (mdir ^ 2 * m) % 4 = 2 := by
    rw [Int.mul_emod, hmdir_sq4, hm4]; norm_num
  have hnot_sq : ∀ t : ℤ, t ^ 2 ≠ mdir ^ 2 * m := by
    intro t ht
    have hmod := int_sq_mod4 t
    rw [ht] at hmod; omega
  have hArot_ne : Arot ≠ 0 := by
    intro h0; apply hnot_sq Brot; rw [← hnorm, h0]; ring
  have hBrot_ne : Brot ≠ 0 := by
    intro h0; apply hnot_sq Arot; rw [← hnorm, h0]; ring
  refine ⟨hnorm, h_eq1, h_eq2, hArot_ne, hBrot_ne, ?_, ?_⟩
  · intro k hkb hk
    have h29_x : (29 : ℤ) ^ k ∣ (29 : ℤ) ^ b := pow_dvd_pow (29 : ℤ) hkb
    have h29_A : (29 : ℤ) ^ k ∣ Arot := by
      have : Arot = 2 * m * (U * V) + Brot * (13 * (29 : ℤ) ^ b) := by linarith only [h_eq2]
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hk (2 * m))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h29_x 13) Brot)
    have hle : (29 : ℤ) ^ k ≤ |Arot| := int_le_abs_of_dvd (by positivity) hArot_ne h29_A
    have hsq : ((29 : ℤ) ^ k) ^ 2 ≤ Arot ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hle 2
      rwa [sq_abs] at this
    have hBpos : 0 < Brot ^ 2 := sq_pos_of_ne_zero hBrot_ne
    linarith only [hsq, hBpos, hnorm]
  · intro k hkb hk
    have h29_x : (29 : ℤ) ^ k ∣ (29 : ℤ) ^ b := pow_dvd_pow (29 : ℤ) hkb
    have h29_B : (29 : ℤ) ^ k ∣ Brot := by
      have : Brot = m * (U ^ 2 - V ^ 2) - Arot * (13 * (29 : ℤ) ^ b) := by linarith only [h_eq1]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hk m)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h29_x 13) Arot)
    have hle : (29 : ℤ) ^ k ≤ |Brot| := int_le_abs_of_dvd (by positivity) hBrot_ne h29_B
    have hsq : ((29 : ℤ) ^ k) ^ 2 ≤ Brot ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hle 2
      rwa [sq_abs] at this
    have hApos : 0 < Arot ^ 2 := sq_pos_of_ne_zero hArot_ne
    linarith only [hsq, hApos, hnorm]

/-- The reduced linear congruence for a primitive sum of squares. Its numerator is even. -/
theorem linear_mod_p2_subspace_setup (N p r s A B m g : ℤ)
    (hNodd : N % 2 = 1) (hp : p = r ^ 2 + s ^ 2) (hm : m = A ^ 2 + B ^ 2)
    (hre : A * (r ^ 2 - s ^ 2) - 2 * B * r * s = N)
    (him : B * (r ^ 2 - s ^ 2) + 2 * A * r * s = 1)
    (hg_pos : 0 < g) (hg_N : g ∣ N) (hg_diff : g ∣ r ^ 2 - s ^ 2)
    (hcop_g : IsCoprime (N / g) ((r ^ 2 - s ^ 2) / g)) :
    let N' := 2 * (N / g) * (r * s)
    let d' := (r ^ 2 - s ^ 2) / g
    IsCoprime N' d' ∧
    (g ∣ B) ∧
    (N' - d' = -(B / g) * p ^ 2) ∧
    (∀ t : ℕ, |N'| ≠ N ^ (2 * t) ∧ |N'| ≠ 1) := by
  dsimp only
  obtain ⟨hmp, hlin, _, _, _, _, hcop_rs⟩ := gaussian_cofactor_identities N p r s A B m hp hm hre him
  have hg_B_p2 : g ∣ B * p ^ 2 := by
    have heq : B * p ^ 2 = (r ^ 2 - s ^ 2) - (2 * N) * (r * s) := by linarith only [hlin]
    rw [heq]
    exact dvd_sub hg_diff (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hg_N 2) (r * s))
  have hcop_g_p2 : IsCoprime g (p ^ 2) := by
    rcases hg_N with ⟨q, hq⟩
    refine ⟨-(q * N), m, ?_⟩
    calc -(q * N) * g + m * p ^ 2 = -(g * q) * N + m * p ^ 2 := by ring
      _ = -N * N + (N ^ 2 + 1) := by rw [← hq, hmp]
      _ = 1 := by ring
  have hg_B : g ∣ B := hcop_g_p2.dvd_of_dvd_mul_right hg_B_p2
  have hg_ne : g ≠ 0 := ne_of_gt hg_pos
  have hN_mul : g * (N / g) = N := Int.mul_ediv_cancel' hg_N
  have hd_mul : g * ((r ^ 2 - s ^ 2) / g) = r ^ 2 - s ^ 2 := Int.mul_ediv_cancel' hg_diff
  have hB_mul : g * (B / g) = B := Int.mul_ediv_cancel' hg_B
  have hcong : 2 * (N / g) * (r * s) - (r ^ 2 - s ^ 2) / g = -(B / g) * p ^ 2 := by
    apply mul_left_cancel₀ hg_ne
    calc g * (2 * (N / g) * (r * s) - (r ^ 2 - s ^ 2) / g)
        = 2 * (g * (N / g)) * (r * s) - g * ((r ^ 2 - s ^ 2) / g) := by ring
      _ = 2 * N * r * s - (r ^ 2 - s ^ 2) := by rw [hN_mul, hd_mul]; ring
      _ = -(B * p ^ 2) := by linarith only [hlin]
      _ = -(g * (B / g) * p ^ 2) := by rw [hB_mul]
      _ = g * (-(B / g) * p ^ 2) := by ring
  have hcop_2rs_d : IsCoprime (2 * (r * s)) ((r ^ 2 - s ^ 2) / g) := by
    rcases hcop_rs with ⟨u, v, huv⟩
    refine ⟨v, u * g, ?_⟩
    calc v * (2 * (r * s)) + u * g * ((r ^ 2 - s ^ 2) / g)
        = u * (g * ((r ^ 2 - s ^ 2) / g)) + v * (2 * r * s) := by ring
      _ = u * (r ^ 2 - s ^ 2) + v * (2 * r * s) := by rw [hd_mul]
      _ = 1 := huv
  have hcop_N'_d' : IsCoprime (2 * (N / g) * (r * s)) ((r ^ 2 - s ^ 2) / g) := by
    have heq : 2 * (N / g) * (r * s) = (N / g) * (2 * (r * s)) := by ring
    rw [heq]
    exact hcop_g.mul_left hcop_2rs_d
  have hN'_even : (2 * (N / g) * (r * s)) % 2 = 0 := by
    have : 2 * (N / g) * (r * s) = 2 * ((N / g) * (r * s)) := by ring
    rw [this]; omega
  have habs_even : |2 * (N / g) * (r * s)| % 2 = 0 := by
    rcases abs_cases (2 * (N / g) * (r * s)) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  refine ⟨hcop_N'_d', hg_B, hcong, ?_⟩
  intro t
  have hNpow_odd : ∀ k : ℕ, N ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih => rw [pow_succ, Int.mul_emod, ih, hNodd]; norm_num
  constructor
  · intro heq; rw [heq] at habs_even; have := hNpow_odd (2 * t); omega
  · intro heq; rw [heq] at habs_even; omega

/-- Normalized coordinates on the circle and bounds for their fourfold product. -/
theorem gaussian_coordinate_cofactor_split (p r s : ℝ) (hp : 0 < p) (hpyth : r ^ 2 + s ^ 2 = p) :
    |r * s| ≤ p / 2 ∧
    |r ^ 2 - s ^ 2| ≤ p ∧
    |r| ≤ Real.sqrt p ∧
    |s| ≤ Real.sqrt p ∧
    |s| * |r ^ 2 - s ^ 2| ≤ p * Real.sqrt p ∧
    |r| * |r ^ 2 - s ^ 2| ≤ p * Real.sqrt p ∧
    |r * s| * |r + s| ≤ p * Real.sqrt p ∧
    |r * s| * |r - s| ≤ p * Real.sqrt p := by
  have hrs : |r * s| ≤ p / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (r - s), sq_nonneg (r + s)]
  have hdiff : |r ^ 2 - s ^ 2| ≤ p := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg r, sq_nonneg s]
  have hr : |r| ≤ Real.sqrt p := by
    have : r ^ 2 ≤ p := by nlinarith [sq_nonneg s]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hs : |s| ≤ Real.sqrt p := by
    have : s ^ 2 ≤ p := by nlinarith [sq_nonneg r]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hsum : |r + s| ≤ Real.sqrt (2 * p) := by
    have : (r + s) ^ 2 ≤ 2 * p := by nlinarith [sq_nonneg (r - s)]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hsub : |r - s| ≤ Real.sqrt (2 * p) := by
    have : (r - s) ^ 2 ≤ 2 * p := by nlinarith [sq_nonneg (r + s)]
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt this
  have hsqrt2 : Real.sqrt (2 * p) ≤ 2 * Real.sqrt p := by
    have h2 : (Real.sqrt (2 * p)) ^ 2 ≤ (2 * Real.sqrt p) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hp.le]
      linarith
    nlinarith [Real.sqrt_nonneg (2 * p), Real.sqrt_nonneg p]
  refine ⟨hrs, hdiff, hr, hs, ?_, ?_, ?_, ?_⟩
  · calc |s| * |r ^ 2 - s ^ 2| ≤ Real.sqrt p * p :=
          mul_le_mul hs hdiff (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = p * Real.sqrt p := by ring
  · calc |r| * |r ^ 2 - s ^ 2| ≤ Real.sqrt p * p :=
          mul_le_mul hr hdiff (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = p * Real.sqrt p := by ring
  · calc |r * s| * |r + s| ≤ (p / 2) * (2 * Real.sqrt p) :=
          mul_le_mul hrs (hsum.trans hsqrt2) (abs_nonneg _) (by positivity)
      _ = p * Real.sqrt p := by ring
  · calc |r * s| * |r - s| ≤ (p / 2) * (2 * Real.sqrt p) :=
          mul_le_mul hrs (hsub.trans hsqrt2) (abs_nonneg _) (by positivity)
      _ = p * Real.sqrt p := by ring

/-! ## The Gaussian Padé polynomial -/

/-- The explicit 8-monomial Gaussian Multi-Order Padé polynomial `P_*(z, μ) ∈ ℤ[i][z, μ]`. -/
def Pstar (z μ : GaussianInt) : GaussianInt :=
  16 * z ^ 2 - (6 * μ ^ 2 - 28 * μ + 54) * z + (-3 * μ ^ 3 + 19 * μ ^ 2 - 45 * μ + 45)

/-- The `ζ`-homogenized 8-monomial polynomial `ζ² P_*(z / ζ, ζ² μ) ∈ ℤ[i][z, μ, ζ]`. -/
def PstarHomog (ζ z μ : GaussianInt) : GaussianInt :=
  16 * z ^ 2 - (6 * ζ ^ 5 * μ ^ 2 - 28 * ζ ^ 3 * μ + 54 * ζ) * z +
    (-3 * ζ ^ 8 * μ ^ 3 + 19 * ζ ^ 6 * μ ^ 2 - 45 * ζ ^ 4 * μ + 45 * ζ ^ 2)

/-- 7. Exact multi-order Taylor identity for `P_*(z, μ)` in `GaussianInt` (proved by `ring`). -/
theorem Pstar_taylor_identity (z μ : GaussianInt) :
    z ^ 6 * Pstar z μ =
      (z - 1) ^ 5 * (16 * z ^ 3 + 26 * z ^ 2 + 15 * z + 3) +
      (μ * z ^ 2 - 1) * (z - 1) ^ 2 * (28 * z ^ 3 + 11 * z ^ 2 - 18 * z - 9) +
      (μ * z ^ 2 - 1) ^ 2 * (-6 * z ^ 3 + 19 * z ^ 2 - 9) -
      3 * (μ * z ^ 2 - 1) ^ 3 := by
  dsimp only [Pstar]
  ring

/-- 8. Exact multi-order Taylor identity for the `ζ`-homogenized polynomial `PstarHomog ζ z μ`. -/
theorem Pstar_homog_taylor_identity (ζ z μ : GaussianInt) :
    z ^ 6 * PstarHomog ζ z μ =
      (z - ζ) ^ 5 * (16 * z ^ 3 + 26 * ζ * z ^ 2 + 15 * ζ ^ 2 * z + 3 * ζ ^ 3) +
      (μ * z ^ 2 - 1) * ζ ^ 3 * (z - ζ) ^ 2 *
        (28 * z ^ 3 + 11 * ζ * z ^ 2 - 18 * ζ ^ 2 * z - 9 * ζ ^ 3) +
      (μ * z ^ 2 - 1) ^ 2 * ζ ^ 5 * (-6 * z ^ 3 + 19 * ζ * z ^ 2 - 9 * ζ ^ 3) -
      3 * ζ ^ 8 * (μ * z ^ 2 - 1) ^ 3 := by
  dsimp only [PstarHomog]
  ring

private lemma gaussian_parity_norm (a : GaussianInt) :
    a.norm % 2 = (a.re + a.im) % 2 := by
  rw [gnorm_eq]
  have hid : a.re ^ 2 + a.im ^ 2 = (a.re + a.im) ^ 2 - 2 * (a.re * a.im) := by ring
  rw [hid]
  have h1 : ((a.re + a.im) ^ 2 - 2 * (a.re * a.im)) % 2 = (a.re + a.im) ^ 2 % 2 := by
    have : (a.re + a.im) ^ 2 - 2 * (a.re * a.im) = (a.re + a.im) ^ 2 + 2 * (-(a.re * a.im)) := by ring
    rw [this]; exact Int.add_mul_emod_self_left _ _ _
  rw [h1]
  have hsq : ∀ n : ℤ, n ^ 2 % 2 = n % 2 := by
    intro n
    set qn : ℤ := n / 2
    have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hrem with h | h
    · have hn : n = 2 * qn := by omega
      have : n ^ 2 = 4 * qn ^ 2 := by rw [hn]; ring
      omega
    · have hn : n = 2 * qn + 1 := by omega
      have : n ^ 2 = 4 * (qn ^ 2 + qn) + 1 := by rw [hn]; ring
      omega
  exact hsq (a.re + a.im)

/-- Ring homomorphism `ℤ[i] →+* ZMod 2` given by `a ↦ (a.re + a.im : ZMod 2)` (mod `1 + i`). -/
private def parityHom : GaussianInt →+* ZMod 2 where
  toFun a := ((a.re + a.im : ℤ) : ZMod 2)
  map_one' := by simp
  map_mul' a b := by
    have hre : (a * b).re = a.re * b.re - a.im * b.im := by
      change a.re * b.re + (-1) * a.im * b.im = _; ring
    have him : (a * b).im = a.re * b.im + a.im * b.re := rfl
    rw [hre, him]
    have hid : (a.re * b.re - a.im * b.im) + (a.re * b.im + a.im * b.re) =
        (a.re + a.im) * (b.re + b.im) - 2 * (a.im * b.im) := by ring
    rw [hid]; push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2]; ring
  map_zero' := by simp
  map_add' a b := by
    change (((a.re + b.re) + (a.im + b.im) : ℤ) : ZMod 2) = _
    push_cast; ring

private lemma parityHom_of_norm_mod2 (a : GaussianInt) (r : ℤ) (h : a.norm % 2 = r) :
    parityHom a = (r : ZMod 2) := by
  have hpar : (a.re + a.im) % 2 = r := by rw [← gaussian_parity_norm]; exact h
  exact zmod2_cast_of_emod (a.re + a.im) r hpar

/-- 9. Unconditional nonvanishing of `P_*(z, μ)` for EVERY odd `N(z)` and even `N(μ)`:
`parityHom (Pstar z μ) = 1` (since `P_*(1, 0) = 7 ≡ 1 mod 2`), hence `P_*(z, μ) ≠ 0`. -/
theorem Pstar_ne_zero (z μ : GaussianInt)
    (hz : z.norm % 2 = 1) (hμ : μ.norm % 2 = 0) :
    Pstar z μ ≠ 0 := by
  have hφz : parityHom z = 1 := by simpa using parityHom_of_norm_mod2 z 1 hz
  have hφμ : parityHom μ = 0 := by simpa using parityHom_of_norm_mod2 μ 0 hμ
  have hval : parityHom (Pstar z μ) = 1 := by
    dsimp only [Pstar]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hφz, hφμ]
    decide
  intro h0
  rw [h0, map_zero] at hval
  exact zero_ne_one hval

/-- 10. Unconditional nonvanishing of `PstarHomog ζ z μ` for EVERY odd `N(ζ)`. -/
theorem Pstar_homog_ne_zero_odd (ζ z μ : GaussianInt)
    (hζ : ζ.norm % 2 = 1) (hz : z.norm % 2 = 1) (hμ : μ.norm % 2 = 0) :
    PstarHomog ζ z μ ≠ 0 := by
  have hφζ : parityHom ζ = 1 := by simpa using parityHom_of_norm_mod2 ζ 1 hζ
  have hφz : parityHom z = 1 := by simpa using parityHom_of_norm_mod2 z 1 hz
  have hφμ : parityHom μ = 0 := by simpa using parityHom_of_norm_mod2 μ 0 hμ
  have hval : parityHom (PstarHomog ζ z μ) = 1 := by
    dsimp only [PstarHomog]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, hφζ, hφz, hφμ]
    decide
  intro h0
  rw [h0, map_zero] at hval
  exact zero_ne_one hval

/-- 10b. Also `PstarHomog ζ z μ ≠ 0` whenever `N(ζ) ≡ 2 (mod 4)` (e.g. `ζ = 1 ± i`),
because `PstarHomog ζ z μ = (1 + i)² · Q` with `parityHom Q = 1`! -/
theorem Pstar_homog_ne_zero_mod4 (ζ z μ : GaussianInt)
    (hζ : ζ.norm % 4 = 2) (hμ : μ.norm % 2 = 0) :
    PstarHomog ζ z μ ≠ 0 := by
  have hdvd_1pi : ∀ w : GaussianInt, w.norm % 2 = 0 → (⟨1, 1⟩ : GaussianInt) ∣ w := by
    intro w hw
    have hpar : (w.re + w.im) % 2 = 0 := by rw [← gaussian_parity_norm]; exact hw
    refine ⟨⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩, ?_⟩
    ext
    · change w.re = 1 * ((w.re + w.im) / 2) + (-1) * 1 * ((w.im - w.re) / 2); omega
    · change w.im = 1 * ((w.im - w.re) / 2) + 1 * ((w.re + w.im) / 2); omega
  obtain ⟨ζ₁, hζ₁⟩ := hdvd_1pi ζ (by omega)
  obtain ⟨μ₁, hμ₁⟩ := hdvd_1pi μ hμ
  have hζ₁_odd : ζ₁.norm % 2 = 1 := by
    have hnorm : ζ.norm = 2 * ζ₁.norm := by
      rw [hζ₁, Zsqrtd.norm_mul]; norm_num [Zsqrtd.norm_def]
    omega
  set π1 : GaussianInt := ⟨1, 1⟩
  have hpi2 : π1 ^ 2 = ⟨0, 2⟩ := by ext <;> decide
  have hfac : PstarHomog ζ z μ = π1 ^ 2 *
      (8 * ⟨0, -1⟩ * z ^ 2 -
        (6 * π1 ^ 5 * ζ₁ ^ 5 * μ₁ ^ 2 - 28 * π1 ^ 2 * ζ₁ ^ 3 * μ₁ + 27 * ⟨1, -1⟩ * ζ₁) * z +
        (-3 * π1 ^ 9 * ζ₁ ^ 8 * μ₁ ^ 3 + 19 * π1 ^ 6 * ζ₁ ^ 6 * μ₁ ^ 2 -
          45 * π1 ^ 3 * ζ₁ ^ 4 * μ₁ + 45 * ζ₁ ^ 2)) := by
    dsimp only [PstarHomog]
    rw [hζ₁, hμ₁]
    have h1 : π1 ^ 2 * (8 * ⟨0, -1⟩ : GaussianInt) = 16 := by ext <;> decide
    have h2 : π1 ^ 2 * (27 * ⟨1, -1⟩ : GaussianInt) = 54 * π1 := by ext <;> decide
    linear_combination z ^ 2 * h1.symm - z * ζ₁ * h2.symm
  have hφπ1 : parityHom π1 = 0 := by decide
  have hφconj : parityHom ⟨1, -1⟩ = 0 := by decide
  have hφζ1 : parityHom ζ₁ = 1 := by simpa using parityHom_of_norm_mod2 ζ₁ 1 hζ₁_odd
  intro h0
  rw [h0] at hfac
  have hπ1_ne : π1 ^ 2 ≠ 0 := by rw [hpi2]; decide
  have hQ0 := (mul_eq_zero.mp hfac.symm).resolve_left hπ1_ne
  have hval := congrArg parityHom hQ0
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_zero,
    hφπ1, hφconj, hφζ1] at hval
  have h8 : (8 : ZMod 2) = 0 := by decide
  have h45 : (45 : ZMod 2) = 1 := by decide
  have hval' : (1 : ZMod 2) = 0 := by
    rw [← hval, h8, h45]; ring
  exact one_ne_zero hval'

/-- Split primes above `29` in `ℤ[i]`: `ϖ = 5 + 2i` and `ϖ̄ = 5 - 2i`. -/
def varpi : GaussianInt := ⟨5, 2⟩
def varpiConj : GaussianInt := ⟨5, -2⟩

private lemma varpi_mul_conj : varpi * varpiConj = 29 := by ext <;> decide
private lemma varpi_norm : varpi.norm = 29 := by decide
private lemma varpiConj_norm : varpiConj.norm = 29 := by decide

private lemma varpi_isCoprime : IsCoprime varpi varpiConj := by
  refine ⟨⟨-9, -1⟩, ⟨6, 7⟩, ?_⟩
  ext <;> decide

/-- 11. Exact `29`-norm factorization in `ℤ[i]`:
(a) If `29^k ∣ w.norm.natAbs`, then there exist `k₁, k₂` with `k₁ + k₂ = k`, `ϖ^k₁ ∣ w`, `ϖ̄^k₂ ∣ w`.
(b) If `ϖ^a ∣ w` and `ϖ̄^c ∣ w`, then `29^(a + c) ∣ w.norm.natAbs`. -/
theorem gaussian_29_factorization :
    (∀ (k : ℕ) (w : GaussianInt), 29 ^ k ∣ w.norm.natAbs →
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧ varpi ^ k₁ ∣ w ∧ varpiConj ^ k₂ ∣ w) ∧
    (∀ (a c : ℕ) (w : GaussianInt), varpi ^ a ∣ w → varpiConj ^ c ∣ w →
      29 ^ (a + c) ∣ w.norm.natAbs) := by
  have hstep : ∀ w : GaussianInt, 29 ∣ w.norm.natAbs → varpi ∣ w ∨ varpiConj ∣ w := by
    intro w hw
    have h29_int : (29 : ℤ) ∣ w.norm := by
      have := Int.natCast_dvd_natCast.mpr hw
      rwa [GaussianInt.abs_natCast_norm] at this
    rw [gnorm_eq] at h29_int
    have hfac : (w.re - 12 * w.im) * (w.re + 12 * w.im) =
        (w.re ^ 2 + w.im ^ 2) - 29 * (5 * w.im ^ 2) := by ring
    have h29_prod : (29 : ℤ) ∣ (w.re - 12 * w.im) * (w.re + 12 * w.im) := by
      rw [hfac]
      exact dvd_sub h29_int (dvd_mul_right 29 (5 * w.im ^ 2))
    have hprime29 : Prime (29 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hprime29.dvd_or_dvd h29_prod with h1 | h2
    · right
      have hre29 : (29 : ℤ) ∣ 5 * w.re - 2 * w.im := by
        have : 5 * w.re - 2 * w.im = 5 * (w.re - 12 * w.im) + 29 * (2 * w.im) := by ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 5) (dvd_mul_right 29 _)
      have him29 : (29 : ℤ) ∣ 2 * w.re + 5 * w.im := by
        have : 2 * w.re + 5 * w.im = 2 * (w.re - 12 * w.im) + 29 * w.im := by ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right h1 2) (dvd_mul_right 29 _)
      rcases hre29 with ⟨q1, hq1⟩
      rcases him29 with ⟨q2, hq2⟩
      refine ⟨⟨q1, q2⟩, ?_⟩
      ext
      · change w.re = 5 * q1 + (-1) * (-2) * q2; linarith
      · change w.im = 5 * q2 + (-2) * q1; linarith
    · left
      have hre29 : (29 : ℤ) ∣ 5 * w.re + 2 * w.im := by
        have : 5 * w.re + 2 * w.im = 5 * (w.re + 12 * w.im) - 29 * (2 * w.im) := by ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h2 5) (dvd_mul_right 29 _)
      have him29 : (29 : ℤ) ∣ 5 * w.im - 2 * w.re := by
        have : 5 * w.im - 2 * w.re = 29 * w.im - 2 * (w.re + 12 * w.im) := by ring
        rw [this]; exact dvd_sub (dvd_mul_right 29 _) (dvd_mul_of_dvd_right h2 2)
      rcases hre29 with ⟨q1, hq1⟩
      rcases him29 with ⟨q2, hq2⟩
      refine ⟨⟨q1, q2⟩, ?_⟩
      ext
      · change w.re = 5 * q1 + (-1) * 2 * q2; linarith
      · change w.im = 5 * q2 + 2 * q1; linarith
  constructor
  · intro k
    induction k with
    | zero =>
      intro w _
      exact ⟨0, 0, rfl, by simp, by simp⟩
    | succ n ih =>
      intro w hw
      have h29 : 29 ∣ w.norm.natAbs := dvd_trans (dvd_pow_self 29 (Nat.succ_ne_zero n)) hw
      rcases hstep w h29 with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hnorm_u : w.norm.natAbs = 29 * u.norm.natAbs := by
          rw [hu, Zsqrtd.norm_mul, varpi_norm, Int.natAbs_mul]; rfl
        rw [hnorm_u, pow_succ'] at hw
        have hu_dvd : 29 ^ n ∣ u.norm.natAbs := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hw
        obtain ⟨k₁, k₂, hsum, hk1, hk2⟩ := ih u hu_dvd
        refine ⟨k₁ + 1, k₂, by omega, ?_, ?_⟩
        · rw [hu, pow_succ']; exact mul_dvd_mul_left varpi hk1
        · rw [hu]; exact dvd_mul_of_dvd_right hk2 varpi
      · have hnorm_u : w.norm.natAbs = 29 * u.norm.natAbs := by
          rw [hu, Zsqrtd.norm_mul, varpiConj_norm, Int.natAbs_mul]; rfl
        rw [hnorm_u, pow_succ'] at hw
        have hu_dvd : 29 ^ n ∣ u.norm.natAbs := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hw
        obtain ⟨k₁, k₂, hsum, hk1, hk2⟩ := ih u hu_dvd
        refine ⟨k₁, k₂ + 1, by omega, ?_, ?_⟩
        · rw [hu]; exact dvd_mul_of_dvd_right hk1 varpiConj
        · rw [hu, pow_succ']; exact mul_dvd_mul_left varpiConj hk2
  · intro a c w ha hc
    have hcop_pow : IsCoprime (varpi ^ a) (varpiConj ^ c) :=
      (varpi_isCoprime.pow_left : IsCoprime (varpi ^ a) varpiConj).pow_right
    have hprod : varpi ^ a * varpiConj ^ c ∣ w := hcop_pow.mul_dvd ha hc
    rcases hprod with ⟨q, hq⟩
    have hnorm : w.norm.natAbs = 29 ^ (a + c) * q.norm.natAbs := by
      rw [hq, Zsqrtd.norm_mul, Zsqrtd.norm_mul, gnorm_pow, gnorm_pow,
        varpi_norm, varpiConj_norm, ← pow_add, Int.natAbs_mul]
      rfl
    exact ⟨q.norm.natAbs, hnorm⟩

/-- Helper: triangle inequality for `Real.sqrt (w.norm : ℝ)` on `GaussianInt`. -/
private lemma gaussian_sqrt_norm_add_le (a b : GaussianInt) :
    Real.sqrt ((a + b).norm : ℝ) ≤ Real.sqrt (a.norm : ℝ) + Real.sqrt (b.norm : ℝ) := by
  have ha0 : (0 : ℝ) ≤ (a.norm : ℝ) := by exact_mod_cast GaussianInt.norm_nonneg a
  have hb0 : (0 : ℝ) ≤ (b.norm : ℝ) := by exact_mod_cast GaussianInt.norm_nonneg b
  have han : (a.norm : ℝ) = (a.re : ℝ) ^ 2 + (a.im : ℝ) ^ 2 := by exact_mod_cast gnorm_eq a
  have hbn : (b.norm : ℝ) = (b.re : ℝ) ^ 2 + (b.im : ℝ) ^ 2 := by exact_mod_cast gnorm_eq b
  have habn : ((a + b).norm : ℝ) = ((a.re : ℝ) + b.re) ^ 2 + ((a.im : ℝ) + b.im) ^ 2 := by
    have : (a + b).norm = (a.re + b.re) ^ 2 + (a.im + b.im) ^ 2 := gnorm_eq (a + b)
    exact_mod_cast this
  have hcs_sq : ((a.re : ℝ) * b.re + a.im * b.im) ^ 2 ≤ (a.norm : ℝ) * (b.norm : ℝ) := by
    rw [han, hbn]
    nlinarith [sq_nonneg ((a.re : ℝ) * b.im - a.im * b.re)]
  have hcs : (a.re : ℝ) * b.re + a.im * b.im ≤ Real.sqrt (a.norm : ℝ) * Real.sqrt (b.norm : ℝ) := by
    have hsq : (Real.sqrt (a.norm : ℝ) * Real.sqrt (b.norm : ℝ)) ^ 2 = (a.norm : ℝ) * (b.norm : ℝ) := by
      rw [mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    by_contra hlt
    push Not at hlt
    have hnn : 0 ≤ Real.sqrt (a.norm : ℝ) * Real.sqrt (b.norm : ℝ) := by positivity
    nlinarith only [hlt, hnn, hsq, hcs_sq]
  have hle_sq : ((a + b).norm : ℝ) ≤ (Real.sqrt (a.norm : ℝ) + Real.sqrt (b.norm : ℝ)) ^ 2 := by
    have hsum_eq : ((a + b).norm : ℝ) = (a.norm : ℝ) + (b.norm : ℝ) + 2 * ((a.re : ℝ) * b.re + a.im * b.im) := by
      rw [habn, han, hbn]; ring
    rw [hsum_eq, add_sq (Real.sqrt (a.norm : ℝ)) (Real.sqrt (b.norm : ℝ)),
      Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    linarith only [hcs]
  calc Real.sqrt ((a + b).norm : ℝ)
      ≤ Real.sqrt ((Real.sqrt (a.norm : ℝ) + Real.sqrt (b.norm : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hle_sq
    _ = Real.sqrt (a.norm : ℝ) + Real.sqrt (b.norm : ℝ) :=
        Real.sqrt_sq (by positivity)

private lemma gaussian_sqrt_norm_sub_le (a b : GaussianInt) :
    Real.sqrt ((a - b).norm : ℝ) ≤ Real.sqrt (a.norm : ℝ) + Real.sqrt (b.norm : ℝ) := by
  rw [sub_eq_add_neg]
  simpa [gnorm_neg] using gaussian_sqrt_norm_add_le a (-b)

private lemma gaussian_sqrt_norm_mul (a b : GaussianInt) :
    Real.sqrt ((a * b).norm : ℝ) = Real.sqrt (a.norm : ℝ) * Real.sqrt (b.norm : ℝ) := by
  rw [Zsqrtd.norm_mul, Int.cast_mul, Real.sqrt_mul (by exact_mod_cast GaussianInt.norm_nonneg a)]

private lemma gaussian_sqrt_norm_intCast (c : ℤ) :
    Real.sqrt ((c : GaussianInt).norm : ℝ) = |(c : ℝ)| := by
  have h : (c : GaussianInt).norm = c ^ 2 := by
    rw [gnorm_eq]; change c ^ 2 + 0 ^ 2 = c ^ 2; ring
  rw [h, Int.cast_pow, Real.sqrt_sq_eq_abs]

private lemma gaussian_sqrt_norm_pow (a : GaussianInt) (n : ℕ) :
    Real.sqrt ((a ^ n).norm : ℝ) = (Real.sqrt (a.norm : ℝ)) ^ n := by
  induction n with
  | zero => simp [Zsqrtd.norm_def]
  | succ k ih =>
    rw [pow_succ, pow_succ, gaussian_sqrt_norm_mul, ih]

/-- Helper: Regime 1 norm bound `((Pstar z μ).norm.natAbs)^4 ≤ 1027^8 * x^7`
for all `b ≥ 22`, `x = 29^b`, `m p^2 = 169 x^2 + 1`, `x^3 ≤ p^4`, `p^16 ≤ x^13`. -/
private lemma Pstar_regime1_norm_bound (b : ℕ) (hb : 22 ≤ b) (z μ : GaussianInt)
    (hmp : μ.norm.natAbs * (z.norm.natAbs) ^ 2 = 169 * (29 ^ b) ^ 2 + 1)
    (hlow : (29 ^ b) ^ 3 ≤ (z.norm.natAbs) ^ 4)
    (hhigh : (z.norm.natAbs) ^ 16 ≤ (29 ^ b) ^ 13) :
    ((Pstar z μ).norm.natAbs) ^ 4 ≤ 1027 ^ 8 * (29 ^ b) ^ 7 := by
  set x : ℕ := 29 ^ b
  set p : ℕ := z.norm.natAbs
  set m : ℕ := μ.norm.natAbs
  have hx_ge : 29 ^ 22 ≤ x := Nat.pow_le_pow_right (by norm_num) hb
  have hx_pos : 0 < x := by positivity
  have hmp_le : m * p ^ 2 ≤ 170 * x ^ 2 := by
    have h1 : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx_pos
    omega
  have hm4_le : m ^ 4 ≤ 170 ^ 4 * x ^ 2 := by
    have h1 : m ^ 4 * p ^ 8 = (m * p ^ 2) ^ 4 := by ring
    have h2 : (m * p ^ 2) ^ 4 ≤ (170 * x ^ 2) ^ 4 := Nat.pow_le_pow_left hmp_le 4
    have h3 : x ^ 6 ≤ p ^ 8 := by
      calc x ^ 6 = (x ^ 3) ^ 2 := by ring
        _ ≤ (p ^ 4) ^ 2 := Nat.pow_le_pow_left hlow 2
        _ = p ^ 8 := by ring
    have h4 : m ^ 4 * x ^ 6 ≤ 170 ^ 4 * x ^ 2 * x ^ 6 := by
      calc m ^ 4 * x ^ 6 ≤ m ^ 4 * p ^ 8 := Nat.mul_le_mul_left _ h3
        _ = (m * p ^ 2) ^ 4 := h1
        _ ≤ (170 * x ^ 2) ^ 4 := h2
        _ = 170 ^ 4 * x ^ 2 * x ^ 6 := by ring
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  have hp4_le_x4 : p ^ 4 ≤ x ^ 4 := by
    by_contra hgt
    push Not at hgt
    have : x ^ 16 < p ^ 16 := by
      calc x ^ 16 = (x ^ 4) ^ 4 := by ring
        _ < (p ^ 4) ^ 4 := Nat.pow_lt_pow_left hgt (by norm_num)
        _ = p ^ 16 := by ring
    have hx13_le : x ^ 13 ≤ x ^ 16 := Nat.pow_le_pow_right hx_pos (by norm_num)
    omega
  have h12 : 6 ^ 8 * (p * m ^ 2) ^ 4 ≤ 1020 ^ 8 * x ^ 7 := by
    have hpm : (p * m ^ 2) ^ 4 * p ^ 12 = (m * p ^ 2) ^ 8 := by ring
    have h1 : (m * p ^ 2) ^ 8 ≤ (170 * x ^ 2) ^ 8 := Nat.pow_le_pow_left hmp_le 8
    have h2 : x ^ 9 ≤ p ^ 12 := by
      calc x ^ 9 = (x ^ 3) ^ 3 := by ring
        _ ≤ (p ^ 4) ^ 3 := Nat.pow_le_pow_left hlow 3
        _ = p ^ 12 := by ring
    have h3 : (p * m ^ 2) ^ 4 * x ^ 9 ≤ 170 ^ 8 * x ^ 7 * x ^ 9 := by
      calc (p * m ^ 2) ^ 4 * x ^ 9 ≤ (p * m ^ 2) ^ 4 * p ^ 12 := Nat.mul_le_mul_left _ h2
        _ = (m * p ^ 2) ^ 8 := hpm
        _ ≤ (170 * x ^ 2) ^ 8 := h1
        _ = 170 ^ 8 * x ^ 7 * x ^ 9 := by ring
    have h4 : (p * m ^ 2) ^ 4 ≤ 170 ^ 8 * x ^ 7 :=
      Nat.le_of_mul_le_mul_right h3 (by positivity)
    calc 6 ^ 8 * (p * m ^ 2) ^ 4 ≤ 6 ^ 8 * (170 ^ 8 * x ^ 7) := Nat.mul_le_mul_left _ h4
      _ = 1020 ^ 8 * x ^ 7 := by ring
  have h20 : 16 ^ 8 * (p ^ 2) ^ 4 ≤ 1 ^ 8 * x ^ 7 := by
    have h16 : 16 ^ 16 ≤ x := le_trans (by norm_num : 16 ^ 16 ≤ 29 ^ 22) hx_ge
    have hsq : (16 ^ 8 * (p ^ 2) ^ 4) ^ 2 ≤ (x ^ 7) ^ 2 := by
      calc (16 ^ 8 * (p ^ 2) ^ 4) ^ 2 = 16 ^ 16 * p ^ 16 := by ring
        _ ≤ x * x ^ 13 := Nat.mul_le_mul h16 hhigh
        _ = (x ^ 7) ^ 2 := by ring
    by_contra hgt
    push Not at hgt
    have hlt : x ^ 7 < 16 ^ 8 * (p ^ 2) ^ 4 := by simpa using hgt
    have := Nat.pow_lt_pow_left hlt (by norm_num : 2 ≠ 0)
    omega
  have h03 : 3 ^ 8 * (m ^ 3) ^ 4 ≤ 1 ^ 8 * x ^ 7 := by
    have hc : 3 ^ 8 * 170 ^ 12 ≤ x := le_trans (by norm_num : 3 ^ 8 * 170 ^ 12 ≤ 29 ^ 22) hx_ge
    calc 3 ^ 8 * (m ^ 3) ^ 4 = 3 ^ 8 * (m ^ 4) ^ 3 := by ring
      _ ≤ 3 ^ 8 * (170 ^ 4 * x ^ 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm4_le 3)
      _ = (3 ^ 8 * 170 ^ 12) * x ^ 6 := by ring
      _ ≤ x * x ^ 6 := Nat.mul_le_mul_right _ hc
      _ = 1 ^ 8 * x ^ 7 := by ring
  have h11 : 28 ^ 8 * (p * m) ^ 4 ≤ 1 ^ 8 * x ^ 7 := by
    have hpm4 : (p * m) ^ 4 * x ^ 3 ≤ 170 ^ 4 * x ^ 5 * x ^ 3 := by
      calc (p * m) ^ 4 * x ^ 3 ≤ (p * m) ^ 4 * p ^ 4 := Nat.mul_le_mul_left _ hlow
        _ = (m * p ^ 2) ^ 4 := by ring
        _ ≤ (170 * x ^ 2) ^ 4 := Nat.pow_le_pow_left hmp_le 4
        _ = 170 ^ 4 * x ^ 5 * x ^ 3 := by ring
    have hpm : (p * m) ^ 4 ≤ 170 ^ 4 * x ^ 5 := Nat.le_of_mul_le_mul_right hpm4 (by positivity)
    have hc : 28 ^ 8 * 170 ^ 4 ≤ x := le_trans (by norm_num : 28 ^ 8 * 170 ^ 4 ≤ 29 ^ 22) hx_ge
    have hx_le : x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
    calc 28 ^ 8 * (p * m) ^ 4 ≤ 28 ^ 8 * (170 ^ 4 * x ^ 5) := Nat.mul_le_mul_left _ hpm
      _ = (28 ^ 8 * 170 ^ 4) * x ^ 5 := by ring
      _ ≤ x ^ 2 * x ^ 5 := Nat.mul_le_mul_right _ (hc.trans hx_le)
      _ = 1 ^ 8 * x ^ 7 := by ring
  have h02 : 19 ^ 8 * (m ^ 2) ^ 4 ≤ 1 ^ 8 * x ^ 7 := by
    have hc : 19 ^ 8 * 170 ^ 8 ≤ x := le_trans (by norm_num : 19 ^ 8 * 170 ^ 8 ≤ 29 ^ 22) hx_ge
    have hx_le : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
    calc 19 ^ 8 * (m ^ 2) ^ 4 = 19 ^ 8 * (m ^ 4) ^ 2 := by ring
      _ ≤ 19 ^ 8 * (170 ^ 4 * x ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm4_le 2)
      _ = (19 ^ 8 * 170 ^ 8) * x ^ 4 := by ring
      _ ≤ x ^ 3 * x ^ 4 := Nat.mul_le_mul_right _ (hc.trans hx_le)
      _ = 1 ^ 8 * x ^ 7 := by ring
  have h10 : 54 ^ 8 * p ^ 4 ≤ 1 ^ 8 * x ^ 7 := by
    have hc : 54 ^ 8 ≤ x := le_trans (by norm_num : 54 ^ 8 ≤ 29 ^ 22) hx_ge
    have hx_le : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
    calc 54 ^ 8 * p ^ 4 ≤ x ^ 3 * x ^ 4 := Nat.mul_le_mul (hc.trans hx_le) hp4_le_x4
      _ = 1 ^ 8 * x ^ 7 := by ring
  have h01 : 45 ^ 8 * m ^ 4 ≤ 1 ^ 8 * x ^ 7 := by
    have hc : 45 ^ 8 * 170 ^ 4 ≤ x := le_trans (by norm_num : 45 ^ 8 * 170 ^ 4 ≤ 29 ^ 22) hx_ge
    have hx_le : x ≤ x ^ 5 := Nat.le_self_pow (by norm_num) x
    calc 45 ^ 8 * m ^ 4 ≤ 45 ^ 8 * (170 ^ 4 * x ^ 2) := Nat.mul_le_mul_left _ hm4_le
      _ = (45 ^ 8 * 170 ^ 4) * x ^ 2 := by ring
      _ ≤ x ^ 5 * x ^ 2 := Nat.mul_le_mul_right _ (hc.trans hx_le)
      _ = 1 ^ 8 * x ^ 7 := by ring
  have h00 : 45 ^ 8 ≤ 1 ^ 8 * x ^ 7 := by
    have hc : 45 ^ 8 ≤ x := le_trans (by norm_num : 45 ^ 8 ≤ 29 ^ 22) hx_ge
    have hx_le : x ≤ x ^ 7 := Nat.le_self_pow (by norm_num) x
    simpa using hc.trans hx_le
  set R : ℝ := Real.sqrt (Real.sqrt (Real.sqrt ((x : ℝ) ^ 7)))
  have hR8 : R ^ 8 = (x : ℝ) ^ 7 := by
    have h1 : R ^ 2 = Real.sqrt (Real.sqrt ((x : ℝ) ^ 7)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : (R ^ 2) ^ 2 = Real.sqrt ((x : ℝ) ^ 7) := by
      rw [h1]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
    calc R ^ 8 = ((R ^ 2) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt ((x : ℝ) ^ 7)) ^ 2 := by rw [h2]
      _ = (x : ℝ) ^ 7 := Real.sq_sqrt (by positivity)
  have hterm : ∀ (c A i j : ℕ), c ^ 8 * (p ^ i * m ^ j) ^ 4 ≤ A ^ 8 * x ^ 7 →
      (c : ℝ) * (Real.sqrt (z.norm : ℝ)) ^ i * (Real.sqrt (μ.norm : ℝ)) ^ j ≤ (A : ℝ) * R := by
    intro c A i j hnat
    have hz_eq : (z.norm : ℝ) = (p : ℝ) := (gnorm_natCast_real z).symm
    have hμ_eq : (μ.norm : ℝ) = (m : ℝ) := (gnorm_natCast_real μ).symm
    set lhs : ℝ := (c : ℝ) * (Real.sqrt (z.norm : ℝ)) ^ i * (Real.sqrt (μ.norm : ℝ)) ^ j
    have hlhs8 : lhs ^ 8 ≤ ((A : ℝ) * R) ^ 8 := by
      have hpow : lhs ^ 8 = (c : ℝ) ^ 8 * ((p : ℝ) ^ i * (m : ℝ) ^ j) ^ 4 := by
        dsimp only [lhs]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hz_eq, hμ_eq]
        have hi : (Real.sqrt (p : ℝ)) ^ (i * 8) = ((p : ℝ) ^ i) ^ 4 := by
          calc (Real.sqrt (p : ℝ)) ^ (i * 8) = ((Real.sqrt (p : ℝ)) ^ 2) ^ (i * 4) := by
                rw [← pow_mul]; congr 1; ring
            _ = (p : ℝ) ^ (i * 4) := by rw [Real.sq_sqrt (by positivity)]
            _ = ((p : ℝ) ^ i) ^ 4 := by rw [pow_mul]
        have hj : (Real.sqrt (m : ℝ)) ^ (j * 8) = ((m : ℝ) ^ j) ^ 4 := by
          calc (Real.sqrt (m : ℝ)) ^ (j * 8) = ((Real.sqrt (m : ℝ)) ^ 2) ^ (j * 4) := by
                rw [← pow_mul]; congr 1; ring
            _ = (m : ℝ) ^ (j * 4) := by rw [Real.sq_sqrt (by positivity)]
            _ = ((m : ℝ) ^ j) ^ 4 := by rw [pow_mul]
        rw [hi, hj]; ring
      have hrhs_eq : ((A : ℝ) * R) ^ 8 = (A : ℝ) ^ 8 * (x : ℝ) ^ 7 := by
        rw [mul_pow, hR8]
      rw [hpow, hrhs_eq]
      exact_mod_cast hnat
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 8 ≠ 0)
    linarith only [hlhs8, this]
  have hPstar_rw : Pstar z μ =
      (16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2 +
      (28 : GaussianInt) * z * μ + (-(54 : GaussianInt)) * z +
      (-(3 : GaussianInt)) * μ ^ 3 + (19 : GaussianInt) * μ ^ 2 +
      (-(45 : GaussianInt)) * μ + (45 : GaussianInt) := by
    dsimp only [Pstar]; ring
  have htri : Real.sqrt ((Pstar z μ).norm : ℝ) ≤
      16 * (Real.sqrt (z.norm : ℝ)) ^ 2 +
      6 * Real.sqrt (z.norm : ℝ) * (Real.sqrt (μ.norm : ℝ)) ^ 2 +
      28 * Real.sqrt (z.norm : ℝ) * Real.sqrt (μ.norm : ℝ) +
      54 * Real.sqrt (z.norm : ℝ) +
      3 * (Real.sqrt (μ.norm : ℝ)) ^ 3 +
      19 * (Real.sqrt (μ.norm : ℝ)) ^ 2 +
      45 * Real.sqrt (μ.norm : ℝ) + 45 := by
    rw [hPstar_rw]
    have t1 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2 +
        (28 : GaussianInt) * z * μ + (-(54 : GaussianInt)) * z +
        (-(3 : GaussianInt)) * μ ^ 3 + (19 : GaussianInt) * μ ^ 2 + (-(45 : GaussianInt)) * μ)
      (45 : GaussianInt)
    have t2 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2 +
        (28 : GaussianInt) * z * μ + (-(54 : GaussianInt)) * z +
        (-(3 : GaussianInt)) * μ ^ 3 + (19 : GaussianInt) * μ ^ 2)
      ((-(45 : GaussianInt)) * μ)
    have t3 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2 +
        (28 : GaussianInt) * z * μ + (-(54 : GaussianInt)) * z +
        (-(3 : GaussianInt)) * μ ^ 3)
      ((19 : GaussianInt) * μ ^ 2)
    have t4 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2 +
        (28 : GaussianInt) * z * μ + (-(54 : GaussianInt)) * z)
      ((-(3 : GaussianInt)) * μ ^ 3)
    have t5 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2 +
        (28 : GaussianInt) * z * μ)
      ((-(54 : GaussianInt)) * z)
    have t6 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2 + (-(6 : GaussianInt)) * z * μ ^ 2)
      ((28 : GaussianInt) * z * μ)
    have t7 := gaussian_sqrt_norm_add_le
      ((16 : GaussianInt) * z ^ 2)
      ((-(6 : GaussianInt)) * z * μ ^ 2)
    have hn : ∀ (c : ℤ), Real.sqrt (((c : GaussianInt)).norm : ℝ) = |(c : ℝ)| :=
      gaussian_sqrt_norm_intCast
    have h_m1 : Real.sqrt (((16 : GaussianInt) * z ^ 2).norm : ℝ) =
        16 * (Real.sqrt (z.norm : ℝ)) ^ 2 := by
      rw [gaussian_sqrt_norm_mul, gaussian_sqrt_norm_pow]
      have : (16 : GaussianInt) = ((16 : ℤ) : GaussianInt) := rfl
      rw [this, hn]; norm_num
    have h_m2 : Real.sqrt (((-(6 : GaussianInt)) * z * μ ^ 2).norm : ℝ) =
        6 * Real.sqrt (z.norm : ℝ) * (Real.sqrt (μ.norm : ℝ)) ^ 2 := by
      rw [gaussian_sqrt_norm_mul, gaussian_sqrt_norm_mul, gaussian_sqrt_norm_pow]
      have : (-(6 : GaussianInt)) = ((-6 : ℤ) : GaussianInt) := by ext <;> decide
      rw [this, hn]; norm_num
    have h_m3 : Real.sqrt (((28 : GaussianInt) * z * μ).norm : ℝ) =
        28 * Real.sqrt (z.norm : ℝ) * Real.sqrt (μ.norm : ℝ) := by
      rw [gaussian_sqrt_norm_mul, gaussian_sqrt_norm_mul]
      have : (28 : GaussianInt) = ((28 : ℤ) : GaussianInt) := rfl
      rw [this, hn]; norm_num
    have h_m4 : Real.sqrt (((-(54 : GaussianInt)) * z).norm : ℝ) =
        54 * Real.sqrt (z.norm : ℝ) := by
      rw [gaussian_sqrt_norm_mul]
      have : (-(54 : GaussianInt)) = ((-54 : ℤ) : GaussianInt) := by ext <;> decide
      rw [this, hn]; norm_num
    have h_m5 : Real.sqrt (((-(3 : GaussianInt)) * μ ^ 3).norm : ℝ) =
        3 * (Real.sqrt (μ.norm : ℝ)) ^ 3 := by
      rw [gaussian_sqrt_norm_mul, gaussian_sqrt_norm_pow]
      have : (-(3 : GaussianInt)) = ((-3 : ℤ) : GaussianInt) := by ext <;> decide
      rw [this, hn]; norm_num
    have h_m6 : Real.sqrt (((19 : GaussianInt) * μ ^ 2).norm : ℝ) =
        19 * (Real.sqrt (μ.norm : ℝ)) ^ 2 := by
      rw [gaussian_sqrt_norm_mul, gaussian_sqrt_norm_pow]
      have : (19 : GaussianInt) = ((19 : ℤ) : GaussianInt) := rfl
      rw [this, hn]; norm_num
    have h_m7 : Real.sqrt (((-(45 : GaussianInt)) * μ).norm : ℝ) =
        45 * Real.sqrt (μ.norm : ℝ) := by
      rw [gaussian_sqrt_norm_mul]
      have : (-(45 : GaussianInt)) = ((-45 : ℤ) : GaussianInt) := by ext <;> decide
      rw [this, hn]; norm_num
    have h_m8 : Real.sqrt ((45 : GaussianInt).norm : ℝ) = 45 := by
      have : (45 : GaussianInt) = ((45 : ℤ) : GaussianInt) := rfl
      rw [this, hn]; norm_num
    linarith only [t1, t2, t3, t4, t5, t6, t7, h_m1, h_m2, h_m3, h_m4, h_m5, h_m6, h_m7, h_m8]
  have b20 : 16 * (Real.sqrt (z.norm : ℝ)) ^ 2 ≤ 1 * R := by
    simpa using hterm 16 1 2 0 (by simpa using h20)
  have b12 : 6 * Real.sqrt (z.norm : ℝ) * (Real.sqrt (μ.norm : ℝ)) ^ 2 ≤ 1020 * R := by
    simpa using hterm 6 1020 1 2 (by simpa using h12)
  have b11 : 28 * Real.sqrt (z.norm : ℝ) * Real.sqrt (μ.norm : ℝ) ≤ 1 * R := by
    simpa using hterm 28 1 1 1 (by simpa using h11)
  have b10 : 54 * Real.sqrt (z.norm : ℝ) ≤ 1 * R := by
    simpa using hterm 54 1 1 0 (by simpa using h10)
  have b03 : 3 * (Real.sqrt (μ.norm : ℝ)) ^ 3 ≤ 1 * R := by
    simpa using hterm 3 1 0 3 (by simpa using h03)
  have b02 : 19 * (Real.sqrt (μ.norm : ℝ)) ^ 2 ≤ 1 * R := by
    simpa using hterm 19 1 0 2 (by simpa using h02)
  have b01 : 45 * Real.sqrt (μ.norm : ℝ) ≤ 1 * R := by
    simpa using hterm 45 1 0 1 (by simpa using h01)
  have b00 : (45 : ℝ) ≤ 1 * R := by
    simpa using hterm 45 1 0 0 (by simpa using h00)
  have hsqrt_le : Real.sqrt ((Pstar z μ).norm : ℝ) ≤ 1027 * R := by
    linarith only [htri, b20, b12, b11, b10, b03, b02, b01, b00]
  have h8 : ((Pstar z μ).norm : ℝ) ^ 4 ≤ (1027 : ℝ) ^ 8 * (x : ℝ) ^ 7 := by
    have hnn : (0 : ℝ) ≤ ((Pstar z μ).norm : ℝ) := by exact_mod_cast GaussianInt.norm_nonneg _
    have hsq8 : (Real.sqrt ((Pstar z μ).norm : ℝ)) ^ 8 = ((Pstar z μ).norm : ℝ) ^ 4 := by
      calc (Real.sqrt ((Pstar z μ).norm : ℝ)) ^ 8
          = ((Real.sqrt ((Pstar z μ).norm : ℝ)) ^ 2) ^ 4 := by ring
        _ = ((Pstar z μ).norm : ℝ) ^ 4 := by rw [Real.sq_sqrt hnn]
    calc ((Pstar z μ).norm : ℝ) ^ 4 = (Real.sqrt ((Pstar z μ).norm : ℝ)) ^ 8 := hsq8.symm
      _ ≤ (1027 * R) ^ 8 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 8
      _ = 1027 ^ 8 * R ^ 8 := by ring
      _ = 1027 ^ 8 * (x : ℝ) ^ 7 := by rw [hR8]
  rw [← gnorm_natCast_real (Pstar z μ)] at h8
  exact_mod_cast h8

/-- 12. **MAIN EFFECTIVE THEOREM — Zero-`ε` `3/8` Cutoff on ALL FOUR CM Group Orders
`#E_d(𝔽_p) ∈ {p + 1 ± 2 r, p + 1 ± 2 s}` (and the full Gaussian square divisor `γ_Y`):**
For EVERY `b ≥ 22`, `x = 29^b`, `z, μ ∈ ℤ[i]` with `Odd z.norm`, `29 ∤ z.norm.natAbs`,
`Even μ.norm`, `μ * z² = 1 - 13 i x`, and `x³ ≤ (z.norm.natAbs)⁴`:
for EVERY Gaussian unit `η ∈ {1, -1, i, -i}` and EVERY `k : ℕ` with `29^k ∣ (z - η).norm.natAbs`:
  `(29^k)^8 ≤ 1027^8 · x^3`   (equivalently `29^k ≤ 1027 · x^(3/8)`). -/
theorem effective_three_eighths_cm_order_cutoff (b : ℕ) (hb : 22 ≤ b)
    (z μ η : GaussianInt)
    (hη : η = 1 ∨ η = -1 ∨ η = ⟨0, 1⟩ ∨ η = ⟨0, -1⟩)
    (hz_odd : z.norm % 2 = 1) (hz_29 : ¬ (29 ∣ z.norm.natAbs))
    (hμ_even : μ.norm % 2 = 0)
    (heq : μ * z ^ 2 = 1 - ⟨0, 13 * (29 : ℤ) ^ b⟩)
    (hlarge : (29 ^ b) ^ 3 ≤ (z.norm.natAbs) ^ 4)
    (k : ℕ) (hk : 29 ^ k ∣ (z - η).norm.natAbs) :
    (29 ^ k) ^ 8 ≤ 1027 ^ 8 * (29 ^ b) ^ 3 := by
  set z' : GaussianInt := star η * z
  set μ' : GaussianInt := η ^ 2 * μ
  have hη_norm : η.norm = 1 := by rcases hη with rfl | rfl | rfl | rfl <;> decide
  have hη_star_norm : (star η).norm = 1 := by rcases hη with rfl | rfl | rfl | rfl <;> decide
  have hη_mul : star η * η = 1 := by rcases hη with rfl | rfl | rfl | rfl <;> (ext <;> decide)
  have hη_sq_mul : η ^ 2 * (star η) ^ 2 = 1 := by
    calc η ^ 2 * (star η) ^ 2 = (star η * η) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hη_mul]
      _ = 1 := one_pow 2
  have hz'_norm : z'.norm = z.norm := by
    rw [Zsqrtd.norm_mul, hη_star_norm, one_mul]
  have hμ'_norm : μ'.norm = μ.norm := by
    rw [Zsqrtd.norm_mul, gnorm_pow, hη_norm, one_pow, one_mul]
  have heq' : μ' * z' ^ 2 = 1 - ⟨0, 13 * (29 : ℤ) ^ b⟩ := by
    calc μ' * z' ^ 2 = (η ^ 2 * (star η) ^ 2) * (μ * z ^ 2) := by dsimp only [z', μ']; ring
      _ = 1 * (μ * z ^ 2) := by rw [hη_sq_mul]
      _ = 1 - ⟨0, 13 * (29 : ℤ) ^ b⟩ := by rw [one_mul, heq]
  have hdiff_norm : (z' - 1).norm.natAbs = (z - η).norm.natAbs := by
    have h1 : z' - 1 = star η * (z - η) := by
      dsimp only [z']; rw [mul_sub, hη_mul]
    rw [h1, Zsqrtd.norm_mul, hη_star_norm, one_mul]
  rw [← hdiff_norm] at hk
  rw [← hz'_norm] at hz_odd hz_29 hlarge
  rw [← hμ'_norm] at hμ_even
  set x : ℕ := 29 ^ b
  set p : ℕ := z'.norm.natAbs
  set m : ℕ := μ'.norm.natAbs
  have hx_ge : 29 ^ 22 ≤ x := Nat.pow_le_pow_right (by norm_num) hb
  have hx_pos : 0 < x := by positivity
  have hmp : m * p ^ 2 = 169 * x ^ 2 + 1 := by
    have hnorm_eq := congrArg Zsqrtd.norm heq'
    rw [Zsqrtd.norm_mul, gnorm_pow] at hnorm_eq
    have hrhs : (1 - (⟨0, 13 * (29 : ℤ) ^ b⟩ : GaussianInt)).norm =
        169 * ((29 : ℤ) ^ b) ^ 2 + 1 := by
      rw [gnorm_eq]
      change (1 - 0) ^ 2 + (0 - 13 * (29 : ℤ) ^ b) ^ 2 = _
      ring
    rw [hrhs] at hnorm_eq
    have h1 : ((m * p ^ 2 : ℕ) : ℤ) = ((169 * x ^ 2 + 1 : ℕ) : ℤ) := by
      push_cast [m, p, x]
      rw [abs_of_nonneg (GaussianInt.norm_nonneg μ'), abs_of_nonneg (GaussianInt.norm_nonneg z')]
      exact hnorm_eq
    exact_mod_cast h1
  obtain ⟨k₁, k₂, hk_sum, hk1_dvd, hk2_dvd⟩ := gaussian_29_factorization.1 k (z' - 1) hk
  have hdel : μ' * z' ^ 2 - 1 = -⟨0, 13 * (29 : ℤ) ^ b⟩ := by rw [heq']; ring
  have hdel_29b : (29 : GaussianInt) ^ b ∣ μ' * z' ^ 2 - 1 := by
    rw [hdel]
    refine ⟨⟨0, -13⟩, ?_⟩
    have hcast : (29 : GaussianInt) ^ b = ⟨(29 : ℤ) ^ b, 0⟩ := natCast_pow_gaussian 29 b
    rw [hcast]
    ext
    · change -(0 : ℤ) = (29 : ℤ) ^ b * 0 + (-1) * 0 * (-13); ring
    · change -(13 * (29 : ℤ) ^ b) = (29 : ℤ) ^ b * (-13) + 0 * 0; ring
  have hdel_varpi : varpi ^ b ∣ μ' * z' ^ 2 - 1 := by
    have : varpi ^ b ∣ (29 : GaussianInt) ^ b := by
      rw [← varpi_mul_conj, mul_pow]; exact dvd_mul_right _ _
    exact dvd_trans this hdel_29b
  have hdel_conj : varpiConj ^ b ∣ μ' * z' ^ 2 - 1 := by
    have : varpiConj ^ b ∣ (29 : GaussianInt) ^ b := by
      rw [← varpi_mul_conj, mul_pow]; exact dvd_mul_left _ _
    exact dvd_trans this hdel_29b
  have hcop_nat : Nat.Coprime 29 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hz_29
  have hcop_int : IsCoprime (29 : ℤ) (z'.norm) := by
    rw [← GaussianInt.abs_natCast_norm z']
    exact_mod_cast hcop_nat.isCoprime
  have hzz : z' * star z' = (z'.norm : GaussianInt) := by
    ext
    · rw [gnorm_eq]; change z'.re * z'.re + (-1) * z'.im * (-z'.im) = z'.re ^ 2 + z'.im ^ 2; ring
    · change z'.re * (-z'.im) + z'.im * z'.re = 0; ring
  have hz'_cop_varpi : IsCoprime varpi z' := by
    rcases hcop_int with ⟨u, v, huv⟩
    refine ⟨(u : GaussianInt) * varpiConj, (v : GaussianInt) * star z', ?_⟩
    have huv' : ((u * 29 + v * z'.norm : ℤ) : GaussianInt) = 1 := by rw [huv]; simp
    calc (u : GaussianInt) * varpiConj * varpi + (v : GaussianInt) * star z' * z'
        = (u : GaussianInt) * (varpi * varpiConj) + (v : GaussianInt) * (z' * star z') := by ring
      _ = (u : GaussianInt) * (29 : GaussianInt) + (v : GaussianInt) * (z'.norm : GaussianInt) := by
          rw [varpi_mul_conj, hzz]
      _ = ((u * 29 + v * z'.norm : ℤ) : GaussianInt) := by push_cast; ring
      _ = 1 := huv'
  have hz'_cop_conj : IsCoprime varpiConj z' := by
    rcases hcop_int with ⟨u, v, huv⟩
    refine ⟨(u : GaussianInt) * varpi, (v : GaussianInt) * star z', ?_⟩
    have huv' : ((u * 29 + v * z'.norm : ℤ) : GaussianInt) = 1 := by rw [huv]; simp
    calc (u : GaussianInt) * varpi * varpiConj + (v : GaussianInt) * star z' * z'
        = (u : GaussianInt) * (varpi * varpiConj) + (v : GaussianInt) * (z' * star z') := by ring
      _ = (u : GaussianInt) * (29 : GaussianInt) + (v : GaussianInt) * (z'.norm : GaussianInt) := by
          rw [varpi_mul_conj, hzz]
      _ = ((u * 29 + v * z'.norm : ℤ) : GaussianInt) := by push_cast; ring
      _ = 1 := huv'
  by_cases hreg : x ^ 13 ≤ p ^ 16
  · -- **REGIME 2 (`x^13 ≤ p^16`):** use `μ' - 1`
    have hμ'_ne1 : μ' - 1 ≠ 0 := by
      intro h0
      have h1 : μ' = 1 := sub_eq_zero.mp h0
      rw [h1] at hμ_even
      norm_num [Zsqrtd.norm_def] at hμ_even
    have hμ'_sub_pos : 0 < (μ' - 1).norm.natAbs := by
      have : 0 < (μ' - 1).norm := GaussianInt.norm_pos.mpr hμ'_ne1
      omega
    have hμ'_id : μ' - 1 = (μ' * z' ^ 2 - 1) - μ' * (z' + 1) * (z' - 1) := by ring
    have h1_dvd : varpi ^ min k₁ b ∣ μ' - 1 := by
      rw [hμ'_id]
      exact dvd_sub
        (dvd_trans (pow_dvd_pow varpi (min_le_right k₁ b)) hdel_varpi)
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow varpi (min_le_left k₁ b)) hk1_dvd) _)
    have h2_dvd : varpiConj ^ min k₂ b ∣ μ' - 1 := by
      rw [hμ'_id]
      exact dvd_sub
        (dvd_trans (pow_dvd_pow varpiConj (min_le_right k₂ b)) hdel_conj)
        (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow varpiConj (min_le_left k₂ b)) hk2_dvd) _)
    have h29_dvd : 29 ^ (min k₁ b + min k₂ b) ∣ (μ' - 1).norm.natAbs :=
      gaussian_29_factorization.2 _ _ _ h1_dvd h2_dvd
    have h29_le : 29 ^ (min k₁ b + min k₂ b) ≤ (μ' - 1).norm.natAbs :=
      Nat.le_of_dvd hμ'_sub_pos h29_dvd
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_mul] at hmp
      omega
    have hsub_le_4m : (μ' - 1).norm.natAbs ≤ 4 * m := by
      have htri : Real.sqrt ((μ' - 1).norm : ℝ) ≤ Real.sqrt (μ'.norm : ℝ) + 1 := by
        have h := gaussian_sqrt_norm_sub_le μ' 1
        have h1 : Real.sqrt ((1 : GaussianInt).norm : ℝ) = 1 := by norm_num [Zsqrtd.norm_def]
        linarith only [h, h1]
      have hμ_cast : (μ'.norm : ℝ) = (m : ℝ) := (gnorm_natCast_real μ').symm
      have hm_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        simpa using Real.sqrt_le_sqrt this
      have hsq : ((μ' - 1).norm : ℝ) ≤ 4 * (m : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((μ' - 1).norm : ℝ) := by exact_mod_cast GaussianInt.norm_nonneg _
        have hle2 : Real.sqrt ((μ' - 1).norm : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
          rw [hμ_cast] at htri; linarith only [htri, hm_ge1]
        calc ((μ' - 1).norm : ℝ) = (Real.sqrt ((μ' - 1).norm : ℝ)) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
          _ = 4 * (Real.sqrt (m : ℝ)) ^ 2 := by ring
          _ = 4 * (m : ℝ) := by rw [Real.sq_sqrt (by positivity)]
      rw [← gnorm_natCast_real (μ' - 1)] at hsq
      exact_mod_cast hsq
    have hm8_le : m ^ 8 ≤ 170 ^ 8 * x ^ 3 := by
      have hmp_le : m * p ^ 2 ≤ 170 * x ^ 2 := by
        have : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx_pos
        omega
      have h1 : m ^ 8 * x ^ 13 ≤ 170 ^ 8 * x ^ 3 * x ^ 13 := by
        calc m ^ 8 * x ^ 13 ≤ m ^ 8 * p ^ 16 := Nat.mul_le_mul_left _ hreg
          _ = (m * p ^ 2) ^ 8 := by ring
          _ ≤ (170 * x ^ 2) ^ 8 := Nat.pow_le_pow_left hmp_le 8
          _ = 170 ^ 8 * x ^ 3 * x ^ 13 := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by positivity)
    have hnorm8 : ((μ' - 1).norm.natAbs) ^ 8 ≤ 680 ^ 8 * x ^ 3 := by
      calc ((μ' - 1).norm.natAbs) ^ 8 ≤ (4 * m) ^ 8 := Nat.pow_le_pow_left hsub_le_4m 8
        _ = 4 ^ 8 * m ^ 8 := by ring
        _ ≤ 4 ^ 8 * (170 ^ 8 * x ^ 3) := Nat.mul_le_mul_left _ hm8_le
        _ = 680 ^ 8 * x ^ 3 := by ring
    have hlt_b : min k₁ b + min k₂ b < b := by
      by_contra hge
      push Not at hge
      have hx_le : x ≤ 29 ^ (min k₁ b + min k₂ b) := Nat.pow_le_pow_right (by norm_num) hge
      have hx8_le : x ^ 8 ≤ 680 ^ 8 * x ^ 3 :=
        (Nat.pow_le_pow_left (hx_le.trans h29_le) 8).trans hnorm8
      have hx5_le : x ^ 5 ≤ 680 ^ 8 := by
        have : x ^ 5 * x ^ 3 ≤ 680 ^ 8 * x ^ 3 := by
          calc x ^ 5 * x ^ 3 = x ^ 8 := by ring
            _ ≤ 680 ^ 8 * x ^ 3 := hx8_le
        exact Nat.le_of_mul_le_mul_right this (by positivity)
      have hbig : 680 ^ 8 < x := lt_of_lt_of_le (by norm_num : 680 ^ 8 < 29 ^ 22) hx_ge
      have hx_le5 : x ≤ x ^ 5 := Nat.le_self_pow (by norm_num) x
      omega
    have hmin_eq : min k₁ b + min k₂ b = k := by omega
    rw [hmin_eq] at h29_le
    calc (29 ^ k) ^ 8 ≤ ((μ' - 1).norm.natAbs) ^ 8 := Nat.pow_le_pow_left h29_le 8
      _ ≤ 680 ^ 8 * x ^ 3 := hnorm8
      _ ≤ 1027 ^ 8 * x ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  · -- **REGIME 1 (`p^16 ≤ x^13`):** use `P_*(z', μ')`!
    push Not at hreg
    have hhigh : p ^ 16 ≤ x ^ 13 := le_of_lt hreg
    have hP_ne : Pstar z' μ' ≠ 0 := Pstar_ne_zero z' μ' hz_odd hμ_even
    have hP_pos : 0 < (Pstar z' μ').norm.natAbs := by
      have : 0 < (Pstar z' μ').norm := GaussianInt.norm_pos.mpr hP_ne
      omega
    have hP_norm4 : ((Pstar z' μ').norm.natAbs) ^ 4 ≤ 1027 ^ 8 * x ^ 7 :=
      Pstar_regime1_norm_bound b hb z' μ' hmp hlarge hhigh
    set a₁ : ℕ := min (5 * k₁) (min (b + 2 * k₁) (2 * b))
    set a₂ : ℕ := min (5 * k₂) (min (b + 2 * k₂) (2 * b))
    have ha1_z6 : varpi ^ a₁ ∣ z' ^ 6 * Pstar z' μ' := by
      rw [Pstar_taylor_identity]
      have h_t1 : varpi ^ a₁ ∣ (z' - 1) ^ 5 :=
        dvd_trans (pow_dvd_pow varpi (min_le_left _ _))
          (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hk1_dvd 5)
      have h_t2 : varpi ^ a₁ ∣ (μ' * z' ^ 2 - 1) * (z' - 1) ^ 2 := by
        have hle : a₁ ≤ b + 2 * k₁ := (min_le_right _ _).trans (min_le_left _ _)
        refine dvd_trans (pow_dvd_pow varpi hle) ?_
        rw [pow_add, mul_comm 2 k₁, pow_mul]
        exact mul_dvd_mul hdel_varpi (pow_dvd_pow_of_dvd hk1_dvd 2)
      have h_t3 : varpi ^ a₁ ∣ (μ' * z' ^ 2 - 1) ^ 2 := by
        have hle : a₁ ≤ 2 * b := (min_le_right _ _).trans (min_le_right _ _)
        refine dvd_trans (pow_dvd_pow varpi hle) ?_
        rw [mul_comm 2 b, pow_mul]
        exact pow_dvd_pow_of_dvd hdel_varpi 2
      have h_t4 : varpi ^ a₁ ∣ (μ' * z' ^ 2 - 1) ^ 3 :=
        dvd_trans h_t3 (by rw [pow_succ]; exact dvd_mul_right _ _)
      exact dvd_sub
        (dvd_add
          (dvd_add (dvd_mul_of_dvd_left h_t1 _) (dvd_mul_of_dvd_left h_t2 _))
          (dvd_mul_of_dvd_left h_t3 _))
        (dvd_mul_of_dvd_right h_t4 3)
    have ha2_z6 : varpiConj ^ a₂ ∣ z' ^ 6 * Pstar z' μ' := by
      rw [Pstar_taylor_identity]
      have h_t1 : varpiConj ^ a₂ ∣ (z' - 1) ^ 5 :=
        dvd_trans (pow_dvd_pow varpiConj (min_le_left _ _))
          (by rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hk2_dvd 5)
      have h_t2 : varpiConj ^ a₂ ∣ (μ' * z' ^ 2 - 1) * (z' - 1) ^ 2 := by
        have hle : a₂ ≤ b + 2 * k₂ := (min_le_right _ _).trans (min_le_left _ _)
        refine dvd_trans (pow_dvd_pow varpiConj hle) ?_
        rw [pow_add, mul_comm 2 k₂, pow_mul]
        exact mul_dvd_mul hdel_conj (pow_dvd_pow_of_dvd hk2_dvd 2)
      have h_t3 : varpiConj ^ a₂ ∣ (μ' * z' ^ 2 - 1) ^ 2 := by
        have hle : a₂ ≤ 2 * b := (min_le_right _ _).trans (min_le_right _ _)
        refine dvd_trans (pow_dvd_pow varpiConj hle) ?_
        rw [mul_comm 2 b, pow_mul]
        exact pow_dvd_pow_of_dvd hdel_conj 2
      have h_t4 : varpiConj ^ a₂ ∣ (μ' * z' ^ 2 - 1) ^ 3 :=
        dvd_trans h_t3 (by rw [pow_succ]; exact dvd_mul_right _ _)
      exact dvd_sub
        (dvd_add
          (dvd_add (dvd_mul_of_dvd_left h_t1 _) (dvd_mul_of_dvd_left h_t2 _))
          (dvd_mul_of_dvd_left h_t3 _))
        (dvd_mul_of_dvd_right h_t4 3)
    have ha1_P : varpi ^ a₁ ∣ Pstar z' μ' :=
      ((hz'_cop_varpi.pow_left : IsCoprime (varpi ^ a₁) z').pow_right :
        IsCoprime (varpi ^ a₁) (z' ^ 6)).dvd_of_dvd_mul_left ha1_z6
    have ha2_P : varpiConj ^ a₂ ∣ Pstar z' μ' :=
      ((hz'_cop_conj.pow_left : IsCoprime (varpiConj ^ a₂) z').pow_right :
        IsCoprime (varpiConj ^ a₂) (z' ^ 6)).dvd_of_dvd_mul_left ha2_z6
    have h29_P : 29 ^ (a₁ + a₂) ∣ (Pstar z' μ').norm.natAbs :=
      gaussian_29_factorization.2 a₁ a₂ (Pstar z' μ') ha1_P ha2_P
    have h29_le_P : 29 ^ (a₁ + a₂) ≤ (Pstar z' μ').norm.natAbs :=
      Nat.le_of_dvd hP_pos h29_P
    have h29_4 : (29 ^ (a₁ + a₂)) ^ 4 ≤ 1027 ^ 8 * x ^ 7 :=
      (Nat.pow_le_pow_left h29_le_P 4).trans hP_norm4
    have h1027_lt_x : 1027 ^ 8 < x := lt_of_lt_of_le (by norm_num : 1027 ^ 8 < 29 ^ 22) hx_ge
    have hsum_lt_2b : a₁ + a₂ < 2 * b := by
      by_contra hge
      push Not at hge
      have h1 : x ^ 8 ≤ (29 ^ (a₁ + a₂)) ^ 4 := by
        calc x ^ 8 = (29 ^ (2 * b)) ^ 4 := by dsimp only [x]; rw [← pow_mul, ← pow_mul]; ring_nf
          _ ≤ (29 ^ (a₁ + a₂)) ^ 4 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hge) 4
      have h2 : x ^ 8 ≤ 1027 ^ 8 * x ^ 7 := h1.trans h29_4
      have h3 : x * x ^ 7 ≤ 1027 ^ 8 * x ^ 7 := by
        calc x * x ^ 7 = x ^ 8 := by ring
          _ ≤ 1027 ^ 8 * x ^ 7 := h2
      have h4 : x ≤ 1027 ^ 8 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      omega
    have hcases : a₁ + a₂ = 5 * k ∨ b + 2 * k ≤ a₁ + a₂ := by
      have ha1_eq : a₁ = 5 * k₁ ∨ a₁ = b + 2 * k₁ ∨ a₁ = 2 * b := by
        dsimp only [a₁]
        rcases min_cases (5 * k₁) (min (b + 2 * k₁) (2 * b)) with ⟨h, _⟩ | ⟨h, _⟩
        · left; exact h
        · right
          rcases min_cases (b + 2 * k₁) (2 * b) with ⟨h', _⟩ | ⟨h', _⟩
          · left; rw [h, h']
          · right; rw [h, h']
      have ha2_eq : a₂ = 5 * k₂ ∨ a₂ = b + 2 * k₂ ∨ a₂ = 2 * b := by
        dsimp only [a₂]
        rcases min_cases (5 * k₂) (min (b + 2 * k₂) (2 * b)) with ⟨h, _⟩ | ⟨h, _⟩
        · left; exact h
        · right
          rcases min_cases (b + 2 * k₂) (2 * b) with ⟨h', _⟩ | ⟨h', _⟩
          · left; rw [h, h']
          · right; rw [h, h']
      rcases ha1_eq with h1 | h1 | h1 <;> rcases ha2_eq with h2 | h2 | h2
      · left; omega
      · right; omega
      · omega
      · right; omega
      · omega
      · omega
      · omega
      · omega
      · omega
    rcases hcases with h5k | hb2k
    · rw [h5k] at h29_4
      have h20 : ((29 ^ k) ^ 8) ^ 5 ≤ (1027 ^ 8 * x ^ 3) ^ 5 := by
        have hpow : (29 ^ (5 * k)) ^ 4 = (29 ^ k) ^ 20 := by
          rw [mul_comm 5 k, pow_mul, ← pow_mul]
        rw [hpow] at h29_4
        have h40 : ((29 ^ k) ^ 8) ^ 5 = ((29 ^ k) ^ 20) ^ 2 := by ring
        have hrhs : (1027 ^ 8 * x ^ 7) ^ 2 ≤ (1027 ^ 8 * x ^ 3) ^ 5 := by
          have h1027_pos : 1 ≤ 1027 ^ 8 := by norm_num
          calc (1027 ^ 8 * x ^ 7) ^ 2 = (1027 ^ 8) ^ 2 * x ^ 14 := by ring
            _ ≤ (1027 ^ 8) ^ 5 * x ^ 15 :=
                Nat.mul_le_mul (Nat.pow_le_pow_right h1027_pos (by norm_num))
                  (Nat.pow_le_pow_right hx_pos (by norm_num))
            _ = (1027 ^ 8 * x ^ 3) ^ 5 := by ring
        rw [h40]
        exact (Nat.pow_le_pow_left h29_4 2).trans hrhs
      by_contra hgt
      push Not at hgt
      have := Nat.pow_lt_pow_left hgt (by norm_num : 5 ≠ 0)
      omega
    · have h1 : (29 ^ k) ^ 8 * x ^ 4 ≤ (29 ^ (a₁ + a₂)) ^ 4 := by
        have hpow : (29 ^ k) ^ 8 * x ^ 4 = (29 ^ (b + 2 * k)) ^ 4 := by
          dsimp only [x]
          rw [pow_add, mul_pow, mul_comm 2 k, pow_mul]
          ring
        rw [hpow]
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hb2k) 4
      have h2 : (29 ^ k) ^ 8 * x ^ 4 ≤ 1027 ^ 8 * x ^ 3 * x ^ 4 := by
        calc (29 ^ k) ^ 8 * x ^ 4 ≤ (29 ^ (a₁ + a₂)) ^ 4 := h1
          _ ≤ 1027 ^ 8 * x ^ 7 := h29_4
          _ = 1027 ^ 8 * x ^ 3 * x ^ 4 := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)

/-- 16. Exact CM elliptic-curve group-order & shifted Gaussian norm identities in `ℤ[i]`:
for `π = ⟨r, s⟩` (`p = r² + s²`) and any shift `ζ = ⟨a, c⟩`:
- `(π² - 1).norm = (p + 1 - 2 r) * (p + 1 + 2 r)`
- `(π² + 1).norm = (p + 1 - 2 s) * (p + 1 + 2 s)`
- `(π² - ζ²).norm = ((r - a)² + (s - c)²) * ((r + a)² + (s + c)²)`. -/
theorem cm_order_gaussian_identities (r s a c : ℤ) :
    let π : GaussianInt := ⟨r, s⟩
    let ζ : GaussianInt := ⟨a, c⟩
    let p : ℤ := r ^ 2 + s ^ 2
    (π - 1).norm = p + 1 - 2 * r ∧
    (π + 1).norm = p + 1 + 2 * r ∧
    (π - ⟨0, 1⟩).norm = p + 1 - 2 * s ∧
    (π + ⟨0, 1⟩).norm = p + 1 + 2 * s ∧
    (π ^ 2 - 1).norm = (p + 1 - 2 * r) * (p + 1 + 2 * r) ∧
    (π ^ 2 + 1).norm = (p + 1 - 2 * s) * (p + 1 + 2 * s) ∧
    (π ^ 2 - ζ ^ 2).norm = ((r - a) ^ 2 + (s - c) ^ 2) * ((r + a) ^ 2 + (s + c) ^ 2) := by
  dsimp only
  have h1 : ((⟨r, s⟩ : GaussianInt) - 1).norm = r ^ 2 + s ^ 2 + 1 - 2 * r := by
    rw [gnorm_eq]; change (r - 1) ^ 2 + (s - 0) ^ 2 = _; ring
  have h2 : ((⟨r, s⟩ : GaussianInt) + 1).norm = r ^ 2 + s ^ 2 + 1 + 2 * r := by
    rw [gnorm_eq]; change (r + 1) ^ 2 + (s + 0) ^ 2 = _; ring
  have h3 : ((⟨r, s⟩ : GaussianInt) - ⟨0, 1⟩).norm = r ^ 2 + s ^ 2 + 1 - 2 * s := by
    rw [gnorm_eq]; change (r - 0) ^ 2 + (s - 1) ^ 2 = _; ring
  have h4 : ((⟨r, s⟩ : GaussianInt) + ⟨0, 1⟩).norm = r ^ 2 + s ^ 2 + 1 + 2 * s := by
    rw [gnorm_eq]; change (r + 0) ^ 2 + (s + 1) ^ 2 = _; ring
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · have h : (⟨r, s⟩ : GaussianInt) ^ 2 - 1 = (⟨r, s⟩ - 1) * (⟨r, s⟩ + 1) := by ring
    rw [h, Zsqrtd.norm_mul, h1, h2]
  · have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by ext <;> decide
    have h : (⟨r, s⟩ : GaussianInt) ^ 2 + 1 = (⟨r, s⟩ - ⟨0, 1⟩) * (⟨r, s⟩ + ⟨0, 1⟩) := by
      calc (⟨r, s⟩ : GaussianInt) ^ 2 + 1 = (⟨r, s⟩ : GaussianInt) ^ 2 - (⟨0, 1⟩ : GaussianInt) ^ 2 := by
            rw [hi2]; ring
        _ = (⟨r, s⟩ - ⟨0, 1⟩) * (⟨r, s⟩ + ⟨0, 1⟩) := by ring
    rw [h, Zsqrtd.norm_mul, h3, h4]
  · have h : (⟨r, s⟩ : GaussianInt) ^ 2 - (⟨a, c⟩ : GaussianInt) ^ 2 =
        (⟨r, s⟩ - ⟨a, c⟩) * (⟨r, s⟩ + ⟨a, c⟩) := by ring
    rw [h, Zsqrtd.norm_mul, gnorm_eq, gnorm_eq]
    change ((r - a) ^ 2 + (s - c) ^ 2) * ((r + a) ^ 2 + (s + c) ^ 2) = _
    rfl

end GaussianPade

#print axioms GaussianPade.gaussian_cofactor_identities
#print axioms GaussianPade.gaussian_cofactor_ne_zero
#print axioms GaussianPade.effective_rs_and_diff_quarter_bound
#print axioms GaussianPade.rotated_direction_29_bound
#print axioms GaussianPade.linear_mod_p2_subspace_setup
#print axioms GaussianPade.gaussian_coordinate_cofactor_split
#print axioms GaussianPade.Pstar_taylor_identity
#print axioms GaussianPade.Pstar_homog_taylor_identity
#print axioms GaussianPade.Pstar_ne_zero
#print axioms GaussianPade.Pstar_homog_ne_zero_odd
#print axioms GaussianPade.Pstar_homog_ne_zero_mod4
#print axioms GaussianPade.gaussian_29_factorization
#print axioms GaussianPade.effective_three_eighths_cm_order_cutoff
#print axioms GaussianPade.cm_order_gaussian_identities
