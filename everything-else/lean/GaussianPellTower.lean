import Mathlib.Tactic

/-!
# Pell-unit forms on a Gaussian prime lattice

The coefficients of powers in the quadratic order with generator
`ω² = N² + 1` give integral binary forms on `p ∣ U - N*V`. This module
proves their prime-power divisibility, quartic and quintic coordinate
bounds, and nonvanishing of every odd-degree form `G_{2k+1,k}` at
`N = 13*29^b` for `k,b ≥ 1`. The real estimate for a general weight
`g` takes the lower bound `g*p^(2*k) ≤ |G_{2k+1,k}|` as a hypothesis.
-/

namespace GaussianPellTower

/-! ## The Pell-unit recurrence and divisibility -/

/-- Multiplication in `ℤ[ω]` with `ω² = N² + 1`. -/
def zwMul (N : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + (N ^ 2 + 1) * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Natural powers in `ℤ[ω]`. -/
def zwPow (N : ℤ) (x : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => zwMul N x (zwPow N x n)

/-- Even-part Pell-unit form `H_{D,r}(N, U, V)`. -/
def H_Dr (D r : ℕ) (N U V : ℤ) : ℤ :=
  (zwMul N (zwPow N (N, 1) r) (zwPow N (U - N * V, V) D)).1

/-- Odd-part Pell-unit form `G_{D,r}(N, U, V)`. -/
def G_Dr (D r : ℕ) (N U V : ℤ) : ℤ :=
  (zwMul N (zwPow N (N, 1) r) (zwPow N (U - N * V, V) D)).2

theorem lin_pow_dvd (N p U V : ℤ) (hrow : p ^ 2 ∣ N ^ 2 + 1) (hlat : p ∣ U - N * V) :
    ∀ D : ℕ,
      p ^ D ∣ (zwPow N (U - N * V, V) D).1 ∧
      (1 ≤ D → p ^ (D - 1) ∣ (zwPow N (U - N * V, V) D).2) := by
  intro D
  induction D with
  | zero =>
    refine ⟨by simp [zwPow], fun h => by omega⟩
  | succ d ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨?_, ?_⟩
    · change p ^ (d + 1) ∣ (U - N * V) * (zwPow N (U - N * V, V) d).1 +
          (N ^ 2 + 1) * V * (zwPow N (U - N * V, V) d).2
      have hterm1 : p ^ (d + 1) ∣ (U - N * V) * (zwPow N (U - N * V, V) d).1 := by
        rw [pow_succ']
        exact mul_dvd_mul hlat ih1
      have hterm2 : p ^ (d + 1) ∣ (N ^ 2 + 1) * V * (zwPow N (U - N * V, V) d).2 := by
        cases d with
        | zero =>
          simp [zwPow]
        | succ d' =>
          have hd2 := ih2 (by omega)
          have hmul : p ^ 2 * p ^ d' ∣ (N ^ 2 + 1) * (zwPow N (U - N * V, V) (d' + 1)).2 :=
            mul_dvd_mul hrow hd2
          have hpow : p ^ (d' + 1 + 1) = p ^ 2 * p ^ d' := by ring
          rw [hpow]
          have hre : (N ^ 2 + 1) * V * (zwPow N (U - N * V, V) (d' + 1)).2 =
              ((N ^ 2 + 1) * (zwPow N (U - N * V, V) (d' + 1)).2) * V := by ring
          rw [hre]
          exact dvd_mul_of_dvd_left hmul V
      exact dvd_add hterm1 hterm2
    · intro _
      change p ^ d ∣ (U - N * V) * (zwPow N (U - N * V, V) d).2 +
          V * (zwPow N (U - N * V, V) d).1
      have hterm1 : p ^ d ∣ (U - N * V) * (zwPow N (U - N * V, V) d).2 := by
        cases d with
        | zero => simp [zwPow]
        | succ d' =>
          have hd2 := ih2 (by omega)
          rw [pow_succ']
          exact mul_dvd_mul hlat hd2
      have hterm2 : p ^ d ∣ V * (zwPow N (U - N * V, V) d).1 :=
        dvd_mul_of_dvd_right ih1 V
      exact dvd_add hterm1 hterm2

/-- Divisibility of the coefficient: `p^(D - 1) ∣ G_{D,r}(N, U, V)` for all `D ≥ 1, r ≥ 0`. -/
theorem G_Dr_dvd (D r : ℕ) (hD : 1 ≤ D) (N p U V : ℤ)
    (hrow : p ^ 2 ∣ N ^ 2 + 1) (hlat : p ∣ U - N * V) :
    p ^ (D - 1) ∣ G_Dr D r N U V := by
  have ⟨h1, h2⟩ := lin_pow_dvd N p U V hrow hlat D
  have h1' : p ^ (D - 1) ∣ (zwPow N (U - N * V, V) D).1 :=
    dvd_trans (pow_dvd_pow p (Nat.sub_le D 1)) h1
  unfold G_Dr zwMul
  exact dvd_add (dvd_mul_of_dvd_right (h2 hD) _) (dvd_mul_of_dvd_right h1' _)

/-- Divisibility of the coefficient: `p^D ∣ H_{D,r}(N, U, V)` for all `D ≥ 0, r ≥ 0`. -/
theorem H_Dr_dvd (D r : ℕ) (N p U V : ℤ)
    (hrow : p ^ 2 ∣ N ^ 2 + 1) (hlat : p ∣ U - N * V) :
    p ^ D ∣ H_Dr D r N U V := by
  have ⟨h1, h2⟩ := lin_pow_dvd N p U V hrow hlat D
  unfold H_Dr zwMul
  refine dvd_add (dvd_mul_of_dvd_right h1 _) ?_
  cases D with
  | zero => simp [zwPow]
  | succ d =>
    have hd2 := h2 (by omega)
    have hpow : p ^ (d + 1) ∣ p ^ 2 * p ^ d := by
      rw [show p ^ 2 * p ^ d = p ^ (d + 1) * p by ring]
      exact dvd_mul_right _ _
    have hmul : p ^ 2 * p ^ d ∣ (N ^ 2 + 1) * (zwPow N (U - N * V, V) (d + 1)).2 :=
      mul_dvd_mul hrow hd2
    have hre : (N ^ 2 + 1) * (zwPow N (N, 1) r).2 * (zwPow N (U - N * V, V) (d + 1)).2 =
        ((N ^ 2 + 1) * (zwPow N (U - N * V, V) (d + 1)).2) * (zwPow N (N, 1) r).2 := by ring
    rw [hre]
    exact dvd_mul_of_dvd_left (dvd_trans hpow hmul) _

def F3 (N U V : ℤ) : ℤ := U ^ 3 + 3 * U * V ^ 2 - 2 * N * V ^ 3

def F4 (N U V : ℤ) : ℤ :=
  U ^ 4 + 6 * U ^ 2 * V ^ 2 - 8 * N * U * V ^ 3 + (4 * N ^ 2 + 1) * V ^ 4

def F5 (N U V : ℤ) : ℤ :=
  2 * N * U ^ 5 + 5 * U ^ 4 * V + 10 * U ^ 2 * V ^ 3 - 10 * N * U * V ^ 4 +
    (4 * N ^ 2 + 1) * V ^ 5

def F7 (N U V : ℤ) : ℤ :=
  (4 * N ^ 2 + 1) * U ^ 7 + 14 * N * U ^ 6 * V + 21 * U ^ 5 * V ^ 2 +
    35 * U ^ 3 * V ^ 4 - 42 * N * U ^ 2 * V ^ 5 + 7 * (4 * N ^ 2 + 1) * U * V ^ 6 -
    4 * N * (2 * N ^ 2 + 1) * V ^ 7

theorem G_3_1_eq_F3 (N U V : ℤ) : G_Dr 3 1 N U V = F3 N U V := by
  simp [G_Dr, zwPow, zwMul, F3]; ring

theorem G_4_1_eq_F4 (N U V : ℤ) : G_Dr 4 1 N U V = F4 N U V := by
  simp [G_Dr, zwPow, zwMul, F4]; ring

theorem G_5_2_eq_F5 (N U V : ℤ) : G_Dr 5 2 N U V = F5 N U V := by
  simp [G_Dr, zwPow, zwMul, F5]; ring

theorem G_7_3_eq_F7 (N U V : ℤ) : G_Dr 7 3 N U V = F7 N U V := by
  simp [G_Dr, zwPow, zwMul, F7]; ring

/-! ## The positive quartic -/

theorem quartic_sum_of_squares (N U V : ℤ) :
    F4 N U V = (U ^ 2 + V ^ 2) ^ 2 + 4 * V ^ 2 * (U - N * V) ^ 2 := by
  unfold F4; ring

theorem quartic_exact_gap (N p U V m : ℤ) (hp : 0 < p) (hm : 0 < m)
    (hrow : p ^ 2 ∣ N ^ 2 + 1) (hlat : p ∣ U - N * V) (hnorm : U ^ 2 + V ^ 2 = m * p) :
    p ^ 2 * (p - m ^ 2) ≤ 4 * V ^ 2 * (U - N * V) ^ 2 := by
  have hdvd : p ^ 3 ∣ F4 N U V := by
    rw [← G_4_1_eq_F4]
    exact G_Dr_dvd 4 1 (by omega) N p U V hrow hlat
  have hpos : 0 < F4 N U V := by
    rw [quartic_sum_of_squares, hnorm]
    have hmp : 0 < m * p := mul_pos hm hp
    have hsq : 0 ≤ 4 * V ^ 2 * (U - N * V) ^ 2 := by positivity
    nlinarith
  have hle : p ^ 3 ≤ F4 N U V := Int.le_of_dvd hpos hdvd
  rw [quartic_sum_of_squares, hnorm] at hle
  nlinarith

/-- Unconditional coordinate gap from `F₄` for all `N ≥ 4` and all `2 m² ≤ p` (`m ≤ √(p/2)`). -/
theorem quartic_coordinate_gap (N p U V m : ℤ) (hN : 4 ≤ N) (hp : 0 < p) (hm : 0 < m)
    (hrow : p ^ 2 ∣ N ^ 2 + 1) (hlat : p ∣ U - N * V) (hnorm : U ^ 2 + V ^ 2 = m * p)
    (hdir : 2 * m ^ 2 ≤ p) :
    p ^ 3 ≤ 32 * N ^ 2 * |V| ^ 4 := by
  have hex := quartic_exact_gap N p U V m hp hm hrow hlat hnorm
  have h8 : p ^ 3 ≤ 8 * V ^ 2 * (U - N * V) ^ 2 := by
    have hpm : p ≤ 2 * (p - m ^ 2) := by omega
    have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
    nlinarith
  have hv4 : |V| ^ 4 = V ^ 4 := by
    have : |V| ^ 2 = V ^ 2 := sq_abs V
    calc |V| ^ 4 = (|V| ^ 2) ^ 2 := by ring
      _ = (V ^ 2) ^ 2 := by rw [this]
      _ = V ^ 4 := by ring
  rw [hv4]
  by_cases hcase : |U| ≤ N * |V|
  · have htri : |U - N * V| ≤ 2 * N * |V| := by
      have h1 : |U - N * V| ≤ |U| + |N * V| := abs_sub U (N * V)
      rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ N)] at h1
      linarith
    have hsq : (U - N * V) ^ 2 ≤ 4 * N ^ 2 * V ^ 2 := by
      have h2 := mul_self_le_mul_self (abs_nonneg _) htri
      rw [← sq, sq_abs] at h2
      have hvs : |V| * |V| = V ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [h2, hvs]
    nlinarith only [h8, hsq, sq_nonneg V]
  · push Not at hcase
    have htri : |U - N * V| ≤ 2 * |U| := by
      have h1 : |U - N * V| ≤ |U| + |N * V| := abs_sub U (N * V)
      rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ N)] at h1
      linarith
    have hsq : (U - N * V) ^ 2 ≤ 4 * U ^ 2 := by
      have h2 := mul_self_le_mul_self (abs_nonneg _) htri
      rw [← sq, sq_abs] at h2
      have hus : |U| * |U| = U ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [h2, hus]
    have h32 : p ^ 3 ≤ 32 * V ^ 2 * U ^ 2 := by nlinarith [sq_nonneg V]
    have hU2 : U ^ 2 ≤ m * p := by nlinarith [sq_nonneg V]
    have hU4 : 2 * U ^ 4 ≤ p ^ 3 := by
      have hU2_sq : U ^ 4 ≤ (m * p) ^ 2 := by
        have := mul_self_le_mul_self (sq_nonneg U) hU2
        nlinarith
      nlinarith [sq_nonneg p]
    have hsq32 : p ^ 6 ≤ 1024 * V ^ 4 * U ^ 4 := by
      have := mul_self_le_mul_self (by positivity : 0 ≤ p ^ 3) h32
      nlinarith
    have h512 : p ^ 6 ≤ 512 * V ^ 4 * p ^ 3 := by
      nlinarith [sq_nonneg (V ^ 2)]
    have hV4 : p ^ 3 ≤ 512 * V ^ 4 := by
      have hp3 : 0 < p ^ 3 := pow_pos hp 3
      nlinarith
    have hN2 : 16 ≤ N ^ 2 := by nlinarith
    nlinarith [sq_nonneg (V ^ 2)]

/-- Quartic direction bound for `N ≥ 4` and `2 m² ≤ p`. -/
theorem quartic_gaussian_direction (N p r s a c : ℤ) (hN : 4 ≤ N) (hp : 0 < p)
    (hrow : p ^ 2 ∣ N ^ 2 + 1) (hgauss : r ^ 2 + s ^ 2 = p) (horient : p ∣ r - N * s)
    (hpos : 0 < a ^ 2 + c ^ 2) (hdir : 2 * (a ^ 2 + c ^ 2) ^ 2 ≤ p) :
    p ^ 3 ≤ 32 * N ^ 2 * |a * s - c * r| ^ 4 := by
  have hrowp : p ∣ N ^ 2 + 1 := dvd_trans ⟨p, by ring⟩ hrow
  have hlat : p ∣ (a * r + c * s) - N * (a * s - c * r) := by
    rw [show (a * r + c * s) - N * (a * s - c * r) =
        (a + c * N) * (r - N * s) + (c * s) * (N ^ 2 + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right horient _) (dvd_mul_of_dvd_right hrowp _)
  have hnorm : (a * r + c * s) ^ 2 + (a * s - c * r) ^ 2 = (a ^ 2 + c ^ 2) * p := by
    rw [← hgauss]; ring
  exact quartic_coordinate_gap N p _ _ _ hN hp hpos hrow hlat hnorm hdir

/-- Sharpness control: on the `F₃` zero branch (`n = 6786, p = 46049797`), `F₄` hits `p³` exactly. -/
theorem quartic_sharp_control :
    let n : ℤ := 6786
    let p : ℤ := n ^ 2 + 1
    let N : ℤ := (n ^ 3 + 3 * n) / 2
    F3 N n 1 = 0 ∧ F4 N n 1 = p ^ 3 ∧ F5 N n 1 = p ^ 4 := by
  decide

/-! ## The quintic and its coordinate bound -/

theorem F5_discriminant (N U V : ℤ) :
    (4 * V ^ 5 * N + U ^ 5 - 5 * U * V ^ 4) ^ 2 -
      (U ^ 2 + V ^ 2) ^ 4 * (U ^ 2 - 4 * V ^ 2) = 4 * V ^ 5 * F5 N U V := by
  unfold F5; ring

private theorem F5_aniso_13 :
    ∀ a b : ZMod 13, 5 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 = 0 → a = 0 ∧ b = 0 := by decide

private theorem F5_aniso_29 :
    ∀ a b : ZMod 29, 5 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 = 0 → a = 0 ∧ b = 0 := by decide

private theorem odd_sq_sub_four_odd_sq_ne_sq_mod8 :
    ∀ u v w : ZMod 8, (u : ZMod 8) * (u : ZMod 8) - 4 * (v : ZMod 8) * (v : ZMod 8) = w * w →
      u = 0 ∨ u = 2 ∨ u = 4 ∨ u = 6 ∨ v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6 := by decide

private theorem F5_prime_pow_dvd (q : ℕ) (hq : Nat.Prime q) (hq5 : ¬ ((q : ℤ) ∣ 5))
    (haniso : ∀ a b : ZMod q, 5 * a ^ 4 + 10 * a ^ 2 * b ^ 2 + b ^ 4 = 0 → a = 0 ∧ b = 0)
    (N u v : ℤ) (hcop : Int.gcd u v = 1) (hzero : F5 N u v = 0) :
    ∀ k : ℕ, (q : ℤ) ^ k ∣ N → (q : ℤ) ^ k ∣ v := by
  intro k
  induction k with
  | zero => intro _; exact one_dvd v
  | succ j ih =>
    intro hN
    have hj : (q : ℤ) ^ j ∣ v := ih (dvd_trans (pow_dvd_pow (q : ℤ) (Nat.le_succ j)) hN)
    rcases hN with ⟨N', hN'⟩
    have hq_prime_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
    cases j with
    | zero =>
      rw [pow_one] at hN' ⊢
      have hmod := congrArg (fun z : ℤ => (z : ZMod q)) hzero
      unfold F5 at hmod
      rw [hN'] at hmod
      push_cast at hmod
      rw [ZMod.natCast_self] at hmod
      have hfac : (v : ZMod q) * (5 * (u : ZMod q) ^ 4 + 10 * (u : ZMod q) ^ 2 * (v : ZMod q) ^ 2 +
          (v : ZMod q) ^ 4) = 0 := by
        linear_combination hmod
      by_contra hndvd
      have hv0 : (v : ZMod q) ≠ 0 := by
        intro hvz
        exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp hvz)
      haveI : Fact (Nat.Prime q) := ⟨hq⟩
      have hpoly0 : 5 * (u : ZMod q) ^ 4 + 10 * (u : ZMod q) ^ 2 * (v : ZMod q) ^ 2 +
          (v : ZMod q) ^ 4 = 0 := (mul_eq_zero.mp hfac).resolve_left hv0
      exact hv0 (haniso _ _ hpoly0).2
    | succ j' =>
      rcases hj with ⟨v', hv'⟩
      have hqv : (q : ℤ) ∣ v := by
        rw [hv']
        exact dvd_mul_of_dvd_left (dvd_pow_self (q : ℤ) (Nat.succ_ne_zero j')) v'
      have hqnu : ¬ ((q : ℤ) ∣ u) := by
        intro hqu
        have hdg : q ∣ Int.gcd u v :=
          Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hqu) (Int.natAbs_dvd_natAbs.mpr hqv)
        rw [hcop] at hdg
        have hle := Nat.le_of_dvd (by norm_num) hdg
        have hq2 := hq.two_le
        omega
      have hq_sub : (q : ℤ) ^ (j' + 2) ∣ 5 * u ^ 4 * v := by
        have heq : 5 * u ^ 4 * v =
            -(2 * N * u ^ 5 + 10 * u ^ 2 * v ^ 3 - 10 * N * u * v ^ 4 + (4 * N ^ 2 + 1) * v ^ 5) := by
          unfold F5 at hzero; linarith
        rw [heq]
        apply dvd_neg.mpr
        have hNdiv : (q : ℤ) ^ (j' + 2) ∣ N := ⟨N', hN'⟩
        have hv1 : (q : ℤ) ^ (j' + 1) ∣ v := ⟨v', hv'⟩
        have hv3 : (q : ℤ) ^ (j' + 2) ∣ v ^ 3 := by
          refine dvd_trans (pow_dvd_pow (q : ℤ) (by omega : j' + 2 ≤ 3 * (j' + 1))) ?_
          rw [mul_comm 3 (j' + 1), pow_mul]
          exact pow_dvd_pow_of_dvd hv1 3
        have hv5 : (q : ℤ) ^ (j' + 2) ∣ v ^ 5 := by
          refine dvd_trans (pow_dvd_pow (q : ℤ) (by omega : j' + 2 ≤ 5 * (j' + 1))) ?_
          rw [mul_comm 5 (j' + 1), pow_mul]
          exact pow_dvd_pow_of_dvd hv1 5
        refine dvd_add (dvd_sub (dvd_add ?_ ?_) ?_) ?_
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hNdiv 2) (u ^ 5)
        · exact dvd_mul_of_dvd_right hv3 (10 * u ^ 2)
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hNdiv 10) u) (v ^ 4)
        · exact dvd_mul_of_dvd_right hv5 (4 * N ^ 2 + 1)
      rw [hv'] at hq_sub
      have hq_div_prod : (q : ℤ) ∣ 5 * u ^ 4 * v' := by
        have hpos : (q : ℤ) ^ (j' + 1) ≠ 0 := pow_ne_zero _ (by have := hq.pos; omega)
        have hre : (q : ℤ) ^ (j' + 2) = (q : ℤ) ^ (j' + 1) * (q : ℤ) := by ring
        have hre2 : 5 * u ^ 4 * ((q : ℤ) ^ (j' + 1) * v') =
            (q : ℤ) ^ (j' + 1) * (5 * u ^ 4 * v') := by ring
        rw [hre, hre2] at hq_sub
        exact (mul_dvd_mul_iff_left hpos).mp hq_sub
      have hqv' : (q : ℤ) ∣ v' := by
        rcases hq_prime_int.dvd_or_dvd hq_div_prod with h5u | hv'd
        · rcases hq_prime_int.dvd_or_dvd h5u with h5 | hu4
          · exact absurd h5 hq5
          · exact absurd (hq_prime_int.dvd_of_dvd_pow hu4) hqnu
        · exact hv'd
      rcases hqv' with ⟨v'', hv''⟩
      refine ⟨v'', ?_⟩
      rw [hv', hv'']
      ring

set_option maxHeartbeats 400000 in
/-- Unconditional nonvanishing of `F₅(13 · 29^b, U, V)` for all `b ≥ 0` and `(U, V) ≠ (0, 0)`. -/
theorem F5_ne_zero (b : ℕ) (U V : ℤ) (hne : U ≠ 0 ∨ V ≠ 0) :
    F5 (13 * 29 ^ b) U V ≠ 0 := by
  intro hzero
  set N : ℤ := 13 * 29 ^ b
  have hN_ge : 13 ≤ N := by
    have : (1 : ℤ) ≤ 29 ^ b := one_le_pow₀ (by norm_num)
    dsimp [N]; nlinarith
  have hN_odd : ¬ ((2 : ℤ) ∣ N) := by
    intro h2
    have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases h2p.dvd_or_dvd h2 with h13 | h29b
    · omega
    · have h29 : (2 : ℤ) ∣ 29 := h2p.dvd_of_dvd_pow h29b
      omega
  obtain ⟨g, u, v, hg, hcop, hU, hV⟩ := Int.exists_gcd_one' (Int.gcd_pos_iff.mpr hne)
  have hscale : F5 N U V = (g : ℤ) ^ 5 * F5 N u v := by
    rw [hU, hV]; unfold F5; ring
  rw [hscale] at hzero
  have hgne : (g : ℤ) ^ 5 ≠ 0 := by positivity
  have hz : F5 N u v = 0 := (mul_eq_zero.mp hzero).resolve_left hgne
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0] at hz
    unfold F5 at hz
    have h2N : 2 * N ≠ 0 := by omega
    have hu5 : u ^ 5 = 0 := by
      have : (2 * N) * u ^ 5 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2N
    have hu0 : u = 0 := eq_zero_of_pow_eq_zero hu5
    rw [hu0, hv0] at hcop
    norm_num at hcop
  -- Discriminant gives an integer `w` with `w^2 = u^2 - 4 * v^2`
  have hdisc := F5_discriminant N u v
  rw [hz, mul_zero, sub_eq_zero] at hdisc
  set B : ℤ := (u ^ 2 + v ^ 2) ^ 2
  have hBpos : 0 < B := by
    have : 0 < u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u, sq_pos_of_ne_zero hv_ne]
    exact sq_pos_of_pos this
  have hB2_dvd : B ^ 2 ∣ (4 * v ^ 5 * N + u ^ 5 - 5 * u * v ^ 4) ^ 2 := by
    refine ⟨u ^ 2 - 4 * v ^ 2, ?_⟩
    rw [hdisc]; dsimp [B]; ring
  have hB_dvd : B ∣ (4 * v ^ 5 * N + u ^ 5 - 5 * u * v ^ 4) := by
    have hnat : B.natAbs ^ 2 ∣ (4 * v ^ 5 * N + u ^ 5 - 5 * u * v ^ 4).natAbs ^ 2 := by
      rw [← Int.natAbs_pow, ← Int.natAbs_pow]
      exact Int.natAbs_dvd_natAbs.mpr hB2_dvd
    have hnat1 : B.natAbs ∣ (4 * v ^ 5 * N + u ^ 5 - 5 * u * v ^ 4).natAbs :=
      (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat
    exact Int.natAbs_dvd_natAbs.mp hnat1
  rcases hB_dvd with ⟨w, hw⟩
  have hw_sq : w ^ 2 = u ^ 2 - 4 * v ^ 2 := by
    have hB2ne : B ^ 2 ≠ 0 := pow_ne_zero 2 hBpos.ne'
    have heq : B ^ 2 * w ^ 2 = B ^ 2 * (u ^ 2 - 4 * v ^ 2) := by
      calc B ^ 2 * w ^ 2 = (B * w) ^ 2 := by ring
        _ = (4 * v ^ 5 * N + u ^ 5 - 5 * u * v ^ 4) ^ 2 := by rw [← hw]
        _ = (u ^ 2 + v ^ 2) ^ 4 * (u ^ 2 - 4 * v ^ 2) := hdisc
        _ = B ^ 2 * (u ^ 2 - 4 * v ^ 2) := by dsimp [B]; ring
    exact mul_left_cancel₀ hB2ne heq
  -- Divisibility: `v ∣ 2 * N`
  have hv_dvd_2N : v ∣ 2 * N := by
    have hv_dvd : v ∣ 2 * N * u ^ 5 := by
      have heq : 2 * N * u ^ 5 =
          v * (-(5 * u ^ 4 + 10 * u ^ 2 * v ^ 2 - 10 * N * u * v ^ 3 + (4 * N ^ 2 + 1) * v ^ 4)) := by
        unfold F5 at hz; linarith
      exact ⟨_, heq⟩
    have hcop_uv : IsCoprime v u := Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcop)
    exact (hcop_uv.pow_right : IsCoprime v (u ^ 5)).dvd_of_dvd_mul_right hv_dvd
  -- `13 ∣ v` and `29 ^ b ∣ v`, hence `N ∣ v`
  have h13_v : (13 : ℤ) ∣ v := by
    have := F5_prime_pow_dvd 13 (by norm_num) (by norm_num) F5_aniso_13 N u v hcop hz 1
      (by dsimp [N]; exact ⟨29 ^ b, by ring⟩)
    simpa using this
  have h29b_v : (29 : ℤ) ^ b ∣ v :=
    F5_prime_pow_dvd 29 (by norm_num) (by norm_num) F5_aniso_29 N u v hcop hz b
      (by dsimp [N]; exact ⟨13, by ring⟩)
  have hN_dvd_v : N ∣ v := by
    have hcop1329 : IsCoprime (13 : ℤ) ((29 : ℤ) ^ b) :=
      (show IsCoprime (13 : ℤ) 29 from Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).pow_right
    exact hcop1329.mul_dvd h13_v h29b_v
  -- Therefore `v = t * N` with `t ∣ 2`, so `t ∈ {1, -1, 2, -2}`
  rcases hN_dvd_v with ⟨t, ht⟩
  have ht_dvd : t ∣ 2 := by
    rw [ht] at hv_dvd_2N
    have hNne : N ≠ 0 := by omega
    have hre : 2 * N = N * 2 := by ring
    rw [hre] at hv_dvd_2N
    exact (mul_dvd_mul_iff_left hNne).mp hv_dvd_2N
  have ht_cases : t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2 := by
    have hnat : t.natAbs ∣ 2 := Int.natAbs_dvd_natAbs.mpr ht_dvd
    have hle : t.natAbs ≤ 2 := Nat.le_of_dvd (by norm_num) hnat
    have hne0 : t ≠ 0 := by intro ht0; rw [ht0, mul_zero] at ht; exact hv_ne ht
    omega
  rcases ht_cases with rfl | rfl | rfl | rfl
  · -- Case `v = N` (odd): `F5 ≡ v * (u + v)^4 ≡ 0 mod 2` forces `u` odd, contradicting `w^2 = u^2 - 4 v^2 mod 8`
    have hu_odd : ¬ ((2 : ℤ) ∣ u) := by
      intro h2u
      rcases h2u with ⟨u', rfl⟩
      have h2v : (2 : ℤ) ∣ v ^ 5 := by
        have heq : v ^ 5 = -(2 * N * (2 * u') ^ 5 + 5 * (2 * u') ^ 4 * v + 10 * (2 * u') ^ 2 * v ^ 3 -
            10 * N * (2 * u') * v ^ 4 + 4 * N ^ 2 * v ^ 5) := by unfold F5 at hz; linarith
        rw [heq]
        refine ⟨-(N * 32 * u' ^ 5 + 40 * u' ^ 4 * v + 20 * u' ^ 2 * v ^ 3 -
            10 * N * u' * v ^ 4 + 2 * N ^ 2 * v ^ 5), by ring⟩
      have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      have h2v1 : (2 : ℤ) ∣ v := h2p.dvd_of_dvd_pow h2v
      rw [ht, mul_one] at h2v1
      exact hN_odd h2v1
    have hmod8 := congrArg (fun z : ℤ => (z : ZMod 8)) hw_sq.symm
    push_cast at hmod8
    have hsq' : (u : ZMod 8) * (u : ZMod 8) - 4 * (v : ZMod 8) * (v : ZMod 8) =
        (w : ZMod 8) * (w : ZMod 8) := by linear_combination hmod8
    have h8 := odd_sq_sub_four_odd_sq_ne_sq_mod8 _ _ _ hsq'
    have h2_of_even : ∀ x : ℤ,
        ((x : ZMod 8) = 0 ∨ (x : ZMod 8) = 2 ∨ (x : ZMod 8) = 4 ∨ (x : ZMod 8) = 6) → (2 : ℤ) ∣ x := by
      intro x hx
      have h2mod : (x : ZMod 2) = 0 := by
        have hproj : ∀ y : ZMod 8, (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) → (ZMod.cast y : ZMod 2) = 0 := by
          decide
        have := hproj (x : ZMod 8) hx
        simpa using this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h2mod
    rcases h8 with h | h | h | h | h | h | h | h
    · exact hu_odd (h2_of_even u (Or.inl h))
    · exact hu_odd (h2_of_even u (Or.inr (Or.inl h)))
    · exact hu_odd (h2_of_even u (Or.inr (Or.inr (Or.inl h))))
    · exact hu_odd (h2_of_even u (Or.inr (Or.inr (Or.inr h))))
    · exact hN_odd (by simpa [ht] using h2_of_even v (Or.inl h))
    · exact hN_odd (by simpa [ht] using h2_of_even v (Or.inr (Or.inl h)))
    · exact hN_odd (by simpa [ht] using h2_of_even v (Or.inr (Or.inr (Or.inl h))))
    · exact hN_odd (by simpa [ht] using h2_of_even v (Or.inr (Or.inr (Or.inr h))))
  · -- Case `v = -N` (odd): identical mod-8 contradiction
    have hv_odd : ¬ ((2 : ℤ) ∣ v) := by
      intro h2v; rw [ht, mul_neg_one, dvd_neg] at h2v; exact hN_odd h2v
    have hu_odd : ¬ ((2 : ℤ) ∣ u) := by
      intro h2u
      rcases h2u with ⟨u', rfl⟩
      have h2v : (2 : ℤ) ∣ v ^ 5 := by
        have heq : v ^ 5 = -(2 * N * (2 * u') ^ 5 + 5 * (2 * u') ^ 4 * v + 10 * (2 * u') ^ 2 * v ^ 3 -
            10 * N * (2 * u') * v ^ 4 + 4 * N ^ 2 * v ^ 5) := by unfold F5 at hz; linarith
        rw [heq]
        refine ⟨-(N * 32 * u' ^ 5 + 40 * u' ^ 4 * v + 20 * u' ^ 2 * v ^ 3 -
            10 * N * u' * v ^ 4 + 2 * N ^ 2 * v ^ 5), by ring⟩
      have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      exact hv_odd (h2p.dvd_of_dvd_pow h2v)
    have hmod8 := congrArg (fun z : ℤ => (z : ZMod 8)) hw_sq.symm
    push_cast at hmod8
    have hsq' : (u : ZMod 8) * (u : ZMod 8) - 4 * (v : ZMod 8) * (v : ZMod 8) =
        (w : ZMod 8) * (w : ZMod 8) := by linear_combination hmod8
    have h8 := odd_sq_sub_four_odd_sq_ne_sq_mod8 _ _ _ hsq'
    have h2_of_even : ∀ x : ℤ,
        ((x : ZMod 8) = 0 ∨ (x : ZMod 8) = 2 ∨ (x : ZMod 8) = 4 ∨ (x : ZMod 8) = 6) → (2 : ℤ) ∣ x := by
      intro x hx
      have h2mod : (x : ZMod 2) = 0 := by
        have hproj : ∀ y : ZMod 8, (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6) → (ZMod.cast y : ZMod 2) = 0 := by
          decide
        have := hproj (x : ZMod 8) hx
        simpa using this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp h2mod
    rcases h8 with h | h | h | h | h | h | h | h
    · exact hu_odd (h2_of_even u (Or.inl h))
    · exact hu_odd (h2_of_even u (Or.inr (Or.inl h)))
    · exact hu_odd (h2_of_even u (Or.inr (Or.inr (Or.inl h))))
    · exact hu_odd (h2_of_even u (Or.inr (Or.inr (Or.inr h))))
    · exact hv_odd (h2_of_even v (Or.inl h))
    · exact hv_odd (h2_of_even v (Or.inr (Or.inl h)))
    · exact hv_odd (h2_of_even v (Or.inr (Or.inr (Or.inl h))))
    · exact hv_odd (h2_of_even v (Or.inr (Or.inr (Or.inr h))))
  · -- Case `v = 2 * N`: `N^2 ∣ (u + 5)` and `|u| ≥ 4 * N > 5` forces `|u| ≥ N^2 - 5`, impossible!
    have hqeq : u ^ 5 + 5 * u ^ 4 + 40 * N ^ 2 * u ^ 2 - 80 * N ^ 4 * u +
        16 * N ^ 4 * (4 * N ^ 2 + 1) = 0 := by
      have h2Nne : 2 * N ≠ 0 := by omega
      have hmul : (2 * N) * (u ^ 5 + 5 * u ^ 4 + 40 * N ^ 2 * u ^ 2 - 80 * N ^ 4 * u +
          16 * N ^ 4 * (4 * N ^ 2 + 1)) = 0 := by
        rw [← hz, ht]; unfold F5; ring
      exact (mul_eq_zero.mp hmul).resolve_left h2Nne
    have hN2_dvd : N ^ 2 ∣ u ^ 4 * (u + 5) := by
      refine ⟨-(40 * u ^ 2 - 80 * N ^ 2 * u + 16 * N ^ 2 * (4 * N ^ 2 + 1)), ?_⟩
      linarith
    have hcop_Nu : IsCoprime N u := by
      have hcop_vu : IsCoprime v u := Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcop)
      rw [ht] at hcop_vu
      exact hcop_vu.of_mul_left_left
    have hN2_u5 : N ^ 2 ∣ u + 5 :=
      ((hcop_Nu.pow_left : IsCoprime (N ^ 2) u).pow_right : IsCoprime (N ^ 2) (u ^ 4)).dvd_of_dvd_mul_left hN2_dvd
    have hu_lb : 4 * N ≤ |u| := by
      have h4v : 16 * N ^ 2 ≤ u ^ 2 := by rw [ht] at hw_sq; nlinarith [sq_nonneg w]
      have habs : (4 * N) ^ 2 ≤ |u| ^ 2 := by rw [sq_abs]; nlinarith
      exact (sq_le_sq₀ (by omega) (abs_nonneg u)).mp habs
    have hu5_ne : u + 5 ≠ 0 := by
      rcases abs_cases u with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> omega
    have hu5_ge : N ^ 2 ≤ |u + 5| := by
      have hd : N ^ 2 ∣ |u + 5| := by
        rcases le_or_gt 0 (u + 5) with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_neg h, Int.dvd_neg]
      exact Int.le_of_dvd (abs_pos.mpr hu5_ne) hd
    set A : ℤ := |u|
    have hA_ge : N ^ 2 - 5 ≤ A := by
      have htri : |u + 5| ≤ A + 5 := by
        have := abs_add_le u 5
        simpa [A] using this
      omega
    have hA164 : 164 ≤ A := by nlinarith
    have hN2_2A : N ^ 2 ≤ 2 * A := by omega
    have hA5_le : A ^ 5 ≤ 5 * A ^ 4 + 40 * N ^ 2 * A ^ 2 + 80 * N ^ 4 * A +
        16 * N ^ 4 * (4 * N ^ 2 + 1) := by
      have h1 : u ^ 5 = -(5 * u ^ 4 + 40 * N ^ 2 * u ^ 2 - 80 * N ^ 4 * u +
          16 * N ^ 4 * (4 * N ^ 2 + 1)) := by linarith
      have hA5 : A ^ 5 = |u ^ 5| := by rw [abs_pow]
      rw [hA5, h1, abs_neg]
      have hu2 : u ^ 2 = A ^ 2 := (sq_abs u).symm
      have hu4 : u ^ 4 = A ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
      have hN4p : 0 ≤ N ^ 4 := pow_nonneg (by omega) 4
      have hN2p : 0 ≤ N ^ 2 := sq_nonneg N
      have hA2p : 0 ≤ A ^ 2 := sq_nonneg A
      have hA4p : 0 ≤ A ^ 4 := pow_nonneg (abs_nonneg u) 4
      have huA : -A ≤ u ∧ u ≤ A := abs_le.mp (le_refl A)
      have h80p : 0 ≤ 80 * N ^ 4 := by positivity
      have h80a : -80 * N ^ 4 * A ≤ -80 * N ^ 4 * u := by
        have := mul_le_mul_of_nonneg_left huA.2 h80p; linarith
      have h80b : -80 * N ^ 4 * u ≤ 80 * N ^ 4 * A := by
        have := mul_le_mul_of_nonneg_left huA.1 h80p; linarith
      have hpos_terms : 0 ≤ 5 * A ^ 4 + 40 * N ^ 2 * A ^ 2 + 16 * N ^ 4 * (4 * N ^ 2 + 1) := by positivity
      rw [hu2, hu4, abs_le]
      constructor <;> linarith
    have hN2p : 0 ≤ N ^ 2 := sq_nonneg N
    have hAp : 0 ≤ A := by omega
    have hN4 : N ^ 4 ≤ 4 * A ^ 2 := by
      have := mul_self_le_mul_self hN2p hN2_2A; linarith
    have hN6 : N ^ 6 ≤ 8 * A ^ 3 := by
      have := mul_le_mul hN2_2A hN4 (by positivity) (by positivity); linarith
    have h40 : 40 * N ^ 2 * A ^ 2 ≤ 80 * A ^ 3 := by
      have := mul_le_mul_of_nonneg_right hN2_2A (by positivity : 0 ≤ 40 * A ^ 2); linarith
    have h80 : 80 * N ^ 4 * A ≤ 320 * A ^ 3 := by
      have := mul_le_mul_of_nonneg_right hN4 (by positivity : 0 ≤ 80 * A); linarith
    have hdom : 5 * A ^ 4 + 40 * N ^ 2 * A ^ 2 + 80 * N ^ 4 * A +
        16 * N ^ 4 * (4 * N ^ 2 + 1) ≤ 5 * A ^ 4 + 912 * A ^ 3 + 64 * A ^ 2 := by
      linarith
    have hlt : 5 * A ^ 2 + 912 * A + 64 < A ^ 3 := by
      have h1 : A ^ 2 ≥ 164 * A := by nlinarith
      nlinarith
    have hlt5 : 5 * A ^ 4 + 912 * A ^ 3 + 64 * A ^ 2 < A ^ 5 := by
      have := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (by omega : 0 < A))
      linarith
    linarith
  · -- Case `v = -2 * N`: symmetric to `v = 2 * N`
    have hqeq : u ^ 5 - 5 * u ^ 4 - 40 * N ^ 2 * u ^ 2 - 80 * N ^ 4 * u -
        16 * N ^ 4 * (4 * N ^ 2 + 1) = 0 := by
      have h2Nne : 2 * N ≠ 0 := by omega
      have hmul : (2 * N) * (u ^ 5 - 5 * u ^ 4 - 40 * N ^ 2 * u ^ 2 - 80 * N ^ 4 * u -
          16 * N ^ 4 * (4 * N ^ 2 + 1)) = 0 := by
        rw [← hz, ht]; unfold F5; ring
      exact (mul_eq_zero.mp hmul).resolve_left h2Nne
    have hN2_dvd : N ^ 2 ∣ u ^ 4 * (u - 5) := by
      refine ⟨40 * u ^ 2 + 80 * N ^ 2 * u + 16 * N ^ 2 * (4 * N ^ 2 + 1), ?_⟩
      linarith
    have hcop_Nu : IsCoprime N u := by
      have hcop_vu : IsCoprime v u := Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcop)
      rw [ht] at hcop_vu
      exact hcop_vu.of_mul_left_left
    have hN2_u5 : N ^ 2 ∣ u - 5 :=
      ((hcop_Nu.pow_left : IsCoprime (N ^ 2) u).pow_right : IsCoprime (N ^ 2) (u ^ 4)).dvd_of_dvd_mul_left hN2_dvd
    have hu_lb : 4 * N ≤ |u| := by
      have h4v : 16 * N ^ 2 ≤ u ^ 2 := by rw [ht] at hw_sq; nlinarith [sq_nonneg w]
      have habs : (4 * N) ^ 2 ≤ |u| ^ 2 := by rw [sq_abs]; nlinarith
      exact (sq_le_sq₀ (by omega) (abs_nonneg u)).mp habs
    have hu5_ne : u - 5 ≠ 0 := by
      rcases abs_cases u with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;> omega
    have hu5_ge : N ^ 2 ≤ |u - 5| := by
      have hd : N ^ 2 ∣ |u - 5| := by
        rcases le_or_gt 0 (u - 5) with h | h
        · rwa [abs_of_nonneg h]
        · rwa [abs_of_neg h, Int.dvd_neg]
      exact Int.le_of_dvd (abs_pos.mpr hu5_ne) hd
    set A : ℤ := |u|
    have hA_ge : N ^ 2 - 5 ≤ A := by
      have htri : |u - 5| ≤ A + 5 := by
        have := abs_sub u 5
        simpa [A] using this
      omega
    have hA164 : 164 ≤ A := by nlinarith
    have hN2_2A : N ^ 2 ≤ 2 * A := by omega
    have hA5_le : A ^ 5 ≤ 5 * A ^ 4 + 40 * N ^ 2 * A ^ 2 + 80 * N ^ 4 * A +
        16 * N ^ 4 * (4 * N ^ 2 + 1) := by
      have h1 : u ^ 5 = 5 * u ^ 4 + 40 * N ^ 2 * u ^ 2 + 80 * N ^ 4 * u +
          16 * N ^ 4 * (4 * N ^ 2 + 1) := by linarith
      have hA5 : A ^ 5 = |u ^ 5| := by rw [abs_pow]
      rw [hA5, h1]
      have hu2 : u ^ 2 = A ^ 2 := (sq_abs u).symm
      have hu4 : u ^ 4 = A ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
      have hN4p : 0 ≤ N ^ 4 := pow_nonneg (by omega) 4
      have huA : -A ≤ u ∧ u ≤ A := abs_le.mp (le_refl A)
      have h80p : 0 ≤ 80 * N ^ 4 := by positivity
      have h80a : -80 * N ^ 4 * A ≤ 80 * N ^ 4 * u := by
        have := mul_le_mul_of_nonneg_left huA.1 h80p; linarith
      have h80b : 80 * N ^ 4 * u ≤ 80 * N ^ 4 * A := by
        have := mul_le_mul_of_nonneg_left huA.2 h80p; linarith
      have hpos_terms : 0 ≤ 5 * A ^ 4 + 40 * N ^ 2 * A ^ 2 + 16 * N ^ 4 * (4 * N ^ 2 + 1) := by positivity
      rw [hu2, hu4, abs_le]
      constructor <;> linarith
    have hN2p : 0 ≤ N ^ 2 := sq_nonneg N
    have hAp : 0 ≤ A := by omega
    have hN4 : N ^ 4 ≤ 4 * A ^ 2 := by
      have := mul_self_le_mul_self hN2p hN2_2A; linarith
    have hN6 : N ^ 6 ≤ 8 * A ^ 3 := by
      have := mul_le_mul hN2_2A hN4 (by positivity) (by positivity); linarith
    have h40 : 40 * N ^ 2 * A ^ 2 ≤ 80 * A ^ 3 := by
      have := mul_le_mul_of_nonneg_right hN2_2A (by positivity : 0 ≤ 40 * A ^ 2); linarith
    have h80 : 80 * N ^ 4 * A ≤ 320 * A ^ 3 := by
      have := mul_le_mul_of_nonneg_right hN4 (by positivity : 0 ≤ 80 * A); linarith
    have hdom : 5 * A ^ 4 + 40 * N ^ 2 * A ^ 2 + 80 * N ^ 4 * A +
        16 * N ^ 4 * (4 * N ^ 2 + 1) ≤ 5 * A ^ 4 + 912 * A ^ 3 + 64 * A ^ 2 := by
      linarith
    have hlt : 5 * A ^ 2 + 912 * A + 64 < A ^ 3 := by
      have h1 : A ^ 2 ≥ 164 * A := by nlinarith
      nlinarith
    have hlt5 : 5 * A ^ 4 + 912 * A ^ 3 + 64 * A ^ 2 < A ^ 5 := by
      have := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (by omega : 0 < A))
      linarith
    linarith

theorem F5_dvd_gV (N U V g : ℤ) (hgV : g ∣ V) (hg2N : g ∣ 2 * N) : g ∣ F5 N U V := by
  unfold F5
  have h1 : g ∣ 2 * N * U ^ 5 := dvd_mul_of_dvd_left hg2N _
  have h2 : g ∣ 5 * U ^ 4 * V := dvd_mul_of_dvd_right hgV _
  have h3 : g ∣ 10 * U ^ 2 * V ^ 3 :=
    dvd_mul_of_dvd_right (dvd_trans hgV ⟨V ^ 2, by ring⟩) _
  have h4 : g ∣ 10 * N * U * V ^ 4 :=
    dvd_mul_of_dvd_right (dvd_trans hgV ⟨V ^ 3, by ring⟩) _
  have h5 : g ∣ (4 * N ^ 2 + 1) * V ^ 5 :=
    dvd_mul_of_dvd_right (dvd_trans hgV ⟨V ^ 4, by ring⟩) _
  exact dvd_add (dvd_sub (dvd_add (dvd_add h1 h2) h3) h4) h5

set_option maxHeartbeats 400000 in
/-- Pure-integer Young/AM-GM bound for `F₅`: for all `N ≥ 377` and `16 N² m⁵ ≤ g² p³`,
`g p⁴ < 9 N² |V|⁵`. -/
theorem F5_coordinate_gap (N p U V m g : ℤ) (hN : 377 ≤ N) (hp : 0 < p) (hm : 0 < m)
    (hg : 0 < g) (hdvd : g * p ^ 4 ∣ F5 N U V) (hne : F5 N U V ≠ 0)
    (hnorm : U ^ 2 + V ^ 2 = m * p) (hshort : 16 * N ^ 2 * m ^ 5 ≤ g ^ 2 * p ^ 3) :
    g * p ^ 4 < 9 * N ^ 2 * |V| ^ 5 := by
  by_contra hle
  push Not at hle
  set R : ℤ := g * p ^ 4
  have hR_pos : 0 < R := mul_pos hg (pow_pos hp 4)
  have hlo : R ≤ |F5 N U V| := by
    have hda : R ∣ |F5 N U V| := by
      rcases le_or_gt 0 (F5 N U V) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_neg h, Int.dvd_neg]
    exact Int.le_of_dvd (abs_pos.mpr hne) hda
  set u : ℤ := |U|
  set v : ℤ := |V|
  have hu_nn : 0 ≤ u := abs_nonneg U
  have hv_nn : 0 ≤ v := abs_nonneg V
  have hu2 : u ^ 2 = U ^ 2 := sq_abs U
  have hv2 : v ^ 2 = V ^ 2 := sq_abs V
  have hnorm_uv : u ^ 2 + v ^ 2 = m * p := by rw [hu2, hv2]; exact hnorm
  have hu2_le : u ^ 2 ≤ m * p := by nlinarith [sq_nonneg v]
  -- Triangle inequality: `|F5| ≤ T1 + T2 + T3 + T4`
  set T1 : ℤ := 2 * N * u ^ 5
  set T2 : ℤ := 5 * (m * p) ^ 2 * v
  set T3 : ℤ := 10 * N * u * v ^ 4
  set T4 : ℤ := 4 * N ^ 2 * v ^ 5
  have htri : |F5 N U V| ≤ T1 + T2 + T3 + T4 := by
    have h5poly : 5 * u ^ 4 * v + 10 * u ^ 2 * v ^ 3 + v ^ 5 ≤ T2 := by
      dsimp [T2]
      rw [← hnorm_uv]
      nlinarith [pow_nonneg hv_nn 5]
    have habs_le : |F5 N U V| ≤ T1 + (5 * u ^ 4 * v + 10 * u ^ 2 * v ^ 3 + v ^ 5) + T3 + T4 := by
      have hU_b : -u ≤ U ∧ U ≤ u := abs_le.mp (le_refl u)
      have hV_b : -v ≤ V ∧ V ≤ v := abs_le.mp (le_refl v)
      have hU4 : U ^ 4 = u ^ 4 := by rw [show U ^ 4 = (U ^ 2) ^ 2 by ring, ← hu2]; ring
      have hV4 : V ^ 4 = v ^ 4 := by rw [show V ^ 4 = (V ^ 2) ^ 2 by ring, ← hv2]; ring
      have hu4p : 0 ≤ u ^ 4 := pow_nonneg hu_nn 4
      have hv4p : 0 ≤ v ^ 4 := pow_nonneg hv_nn 4
      have hu2p : 0 ≤ u ^ 2 := sq_nonneg u
      have hv2p : 0 ≤ v ^ 2 := sq_nonneg v
      have hN2p : 0 ≤ N ^ 2 := sq_nonneg N
      have hmul_sym : ∀ {c x a : ℤ}, 0 ≤ c → -a ≤ x → x ≤ a → -(c * a) ≤ c * x ∧ c * x ≤ c * a := by
        intro c x a hc h1 h2
        exact ⟨by have := mul_le_mul_of_nonneg_left h1 hc; linarith,
               mul_le_mul_of_nonneg_left h2 hc⟩
      have ht1 : -T1 ≤ 2 * N * U ^ 5 ∧ 2 * N * U ^ 5 ≤ T1 := by
        dsimp [T1]; rw [show U ^ 5 = U ^ 4 * U by ring, hU4, show 2 * N * (u ^ 4 * U) = (2 * N * u ^ 4) * U by ring,
          show 2 * N * u ^ 5 = (2 * N * u ^ 4) * u by ring]
        exact hmul_sym (by positivity) hU_b.1 hU_b.2
      have ht2a : -(5 * u ^ 4 * v) ≤ 5 * u ^ 4 * V ∧ 5 * u ^ 4 * V ≤ 5 * u ^ 4 * v :=
        hmul_sym (by positivity) hV_b.1 hV_b.2
      have ht2b : -(10 * u ^ 2 * v ^ 3) ≤ 10 * u ^ 2 * V ^ 3 ∧ 10 * u ^ 2 * V ^ 3 ≤ 10 * u ^ 2 * v ^ 3 := by
        rw [show V ^ 3 = V ^ 2 * V by ring, ← hv2, show 10 * u ^ 2 * (v ^ 2 * V) = (10 * u ^ 2 * v ^ 2) * V by ring,
          show 10 * u ^ 2 * v ^ 3 = (10 * u ^ 2 * v ^ 2) * v by ring]
        exact hmul_sym (by positivity) hV_b.1 hV_b.2
      have ht3 : -T3 ≤ -10 * N * U * V ^ 4 ∧ -10 * N * U * V ^ 4 ≤ T3 := by
        dsimp [T3]; rw [hV4]
        have h := hmul_sym (c := 10 * N * v ^ 4) (by positivity) hU_b.1 hU_b.2
        exact ⟨by linarith, by linarith⟩
      have ht4 : -(T4 + v ^ 5) ≤ (4 * N ^ 2 + 1) * V ^ 5 ∧ (4 * N ^ 2 + 1) * V ^ 5 ≤ T4 + v ^ 5 := by
        dsimp [T4]; rw [show V ^ 5 = V ^ 4 * V by ring, hV4,
          show (4 * N ^ 2 + 1) * (v ^ 4 * V) = ((4 * N ^ 2 + 1) * v ^ 4) * V by ring,
          show 4 * N ^ 2 * v ^ 5 + v ^ 5 = ((4 * N ^ 2 + 1) * v ^ 4) * v by ring]
        exact hmul_sym (by positivity) hV_b.1 hV_b.2
      unfold F5
      rw [hU4, ← hu2, abs_le]
      constructor <;> linarith [ht1.1, ht1.2, ht2a.1, ht2a.2, ht2b.1, ht2b.2, ht3.1, ht3.2, ht4.1, ht4.2]
    linarith
  -- Bound 1: `2 * T1 ≤ R`
  have hmp5 : 16 * N ^ 2 * (m * p) ^ 5 ≤ R ^ 2 := by
    have hre : 16 * N ^ 2 * (m * p) ^ 5 = (16 * N ^ 2 * m ^ 5) * p ^ 5 := by ring
    have hre2 : R ^ 2 = (g ^ 2 * p ^ 3) * p ^ 5 := by dsimp [R]; ring
    rw [hre, hre2]
    exact mul_le_mul_of_nonneg_right hshort (pow_nonneg hp.le 5)
  have hT1 : 2 * T1 ≤ R := by
    have hsq : (2 * T1) ^ 2 ≤ R ^ 2 := by
      have hu10 : u ^ 10 ≤ (m * p) ^ 5 := by
        rw [show u ^ 10 = (u ^ 2) ^ 5 by ring]
        exact pow_le_pow_left₀ (sq_nonneg u) hu2_le 5
      calc (2 * T1) ^ 2 = 16 * N ^ 2 * u ^ 10 := by dsimp [T1]; ring
        _ ≤ 16 * N ^ 2 * (m * p) ^ 5 := mul_le_mul_of_nonneg_left hu10 (by positivity)
        _ ≤ R ^ 2 := hmp5
    exact (sq_le_sq₀ (by positivity) hR_pos.le).mp hsq
  -- Bound 2: `100 * T2 ≤ R`
  have hT2 : 100 * T2 ≤ R := by
    have hN6 : (500 : ℤ) ^ 5 ≤ 256 * 9 * N ^ 6 := by
      have h1 : (377 : ℤ) ^ 6 ≤ N ^ 6 := pow_le_pow_left₀ (by norm_num) hN 6
      have h2 : (500 : ℤ) ^ 5 ≤ 256 * 9 * (377 : ℤ) ^ 6 := by norm_num
      nlinarith
    have hpow5 : (100 * T2) ^ 5 ≤ R ^ 5 := by
      have hmp10 : 256 * N ^ 4 * (m * p) ^ 10 ≤ R ^ 4 := by
        have := mul_self_le_mul_self (by positivity : 0 ≤ 16 * N ^ 2 * (m * p) ^ 5) hmp5
        nlinarith
      have hprod : (256 * N ^ 4 * (m * p) ^ 10) * (9 * N ^ 2 * v ^ 5) ≤ R ^ 4 * R :=
        mul_le_mul hmp10 hle (by positivity) (by positivity)
      have hcoeff : (100 * T2) ^ 5 * (256 * 9 * N ^ 6) =
          (500 : ℤ) ^ 5 * ((256 * N ^ 4 * (m * p) ^ 10) * (9 * N ^ 2 * v ^ 5)) := by
        dsimp [T2]; ring
      have hstep : (100 * T2) ^ 5 * (256 * 9 * N ^ 6) ≤ R ^ 5 * (256 * 9 * N ^ 6) := by
        rw [hcoeff]
        have hstep1 : (500 : ℤ) ^ 5 * ((256 * N ^ 4 * (m * p) ^ 10) * (9 * N ^ 2 * v ^ 5)) ≤
            (500 : ℤ) ^ 5 * R ^ 5 := by
          have : R ^ 4 * R = R ^ 5 := by ring
          rw [this] at hprod
          exact mul_le_mul_of_nonneg_left hprod (by norm_num)
        have hstep2 : (500 : ℤ) ^ 5 * R ^ 5 ≤ (256 * 9 * N ^ 6) * R ^ 5 :=
          mul_le_mul_of_nonneg_right hN6 (pow_nonneg hR_pos.le 5)
        nlinarith
      have hpos : 0 < 256 * 9 * N ^ 6 := by positivity
      exact le_of_mul_le_mul_right hstep hpos
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hR_pos.le (by norm_num : 5 ≠ 0)
    linarith
  -- Bound 3: `25 * T3 ≤ R`
  have hT3 : 25 * T3 ≤ R := by
    have hN8 : (250 : ℤ) ^ 10 ≤ 16 * 9 ^ 8 * N ^ 8 := by
      have h1 : (377 : ℤ) ^ 8 ≤ N ^ 8 := pow_le_pow_left₀ (by norm_num) hN 8
      have h2 : (250 : ℤ) ^ 10 ≤ 16 * 9 ^ 8 * (377 : ℤ) ^ 8 := by norm_num
      nlinarith
    have hpow10 : (25 * T3) ^ 10 ≤ R ^ 10 := by
      have hu10 : u ^ 10 ≤ (m * p) ^ 5 := by
        rw [show u ^ 10 = (u ^ 2) ^ 5 by ring]
        exact pow_le_pow_left₀ (sq_nonneg u) hu2_le 5
      have hv40 : (9 * N ^ 2 * v ^ 5) ^ 8 ≤ R ^ 8 :=
        pow_le_pow_left₀ (by positivity) hle 8
      have hprod : (16 * N ^ 2 * (m * p) ^ 5) * (9 * N ^ 2 * v ^ 5) ^ 8 ≤ R ^ 2 * R ^ 8 :=
        mul_le_mul hmp5 hv40 (by positivity) (by positivity)
      have hprod_u : (16 * N ^ 2 * u ^ 10) * (9 * N ^ 2 * v ^ 5) ^ 8 ≤ R ^ 10 := by
        have hle_u : 16 * N ^ 2 * u ^ 10 ≤ 16 * N ^ 2 * (m * p) ^ 5 :=
          mul_le_mul_of_nonneg_left hu10 (by positivity)
        have := mul_le_mul_of_nonneg_right hle_u (by positivity : 0 ≤ (9 * N ^ 2 * v ^ 5) ^ 8)
        nlinarith [show R ^ 2 * R ^ 8 = R ^ 10 by ring]
      have hcoeff : (25 * T3) ^ 10 * (16 * 9 ^ 8 * N ^ 8) =
          (250 : ℤ) ^ 10 * ((16 * N ^ 2 * u ^ 10) * (9 * N ^ 2 * v ^ 5) ^ 8) := by
        dsimp [T3]; ring
      have hstep : (25 * T3) ^ 10 * (16 * 9 ^ 8 * N ^ 8) ≤ R ^ 10 * (16 * 9 ^ 8 * N ^ 8) := by
        rw [hcoeff]
        have h1 : (250 : ℤ) ^ 10 * ((16 * N ^ 2 * u ^ 10) * (9 * N ^ 2 * v ^ 5) ^ 8) ≤
            (250 : ℤ) ^ 10 * R ^ 10 := mul_le_mul_of_nonneg_left hprod_u (by norm_num)
        have h2 : (250 : ℤ) ^ 10 * R ^ 10 ≤ (16 * 9 ^ 8 * N ^ 8) * R ^ 10 :=
          mul_le_mul_of_nonneg_right hN8 (pow_nonneg hR_pos.le 10)
        nlinarith
      have hpos : 0 < 16 * 9 ^ 8 * N ^ 8 := by positivity
      exact le_of_mul_le_mul_right hstep hpos
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hR_pos.le (by norm_num : 10 ≠ 0)
    linarith
  -- Combine: `180 * |F5| ≤ 90 R + 1.8 R + 7.2 R + 80 R = 179 R < 180 R`
  have hT4 : 9 * T4 ≤ 4 * R := by dsimp [T4]; linarith
  linarith

/-- Quintic direction bound under the divisibility, coprimality and radius hypotheses. -/
theorem F5_gaussian_direction (b : ℕ) (hb : 1 ≤ b) (p r s a c g : ℤ) (hp : 0 < p) (hg : 0 < g)
    (hrow : p ^ 2 ∣ (13 * 29 ^ b) ^ 2 + 1) (hgauss : r ^ 2 + s ^ 2 = p)
    (horient : p ∣ r - 13 * 29 ^ b * s) (hpos : 0 < a ^ 2 + c ^ 2)
    (hgV : g ∣ a * s - c * r) (hg2N : g ∣ 2 * (13 * 29 ^ b)) (hcop : IsCoprime g p)
    (hshort : 16 * (13 * 29 ^ b) ^ 2 * (a ^ 2 + c ^ 2) ^ 5 ≤ g ^ 2 * p ^ 3) :
    g * p ^ 4 < 9 * (13 * 29 ^ b) ^ 2 * |a * s - c * r| ^ 5 := by
  set N : ℤ := 13 * 29 ^ b
  have hN377 : 377 ≤ N := by
    have h29 : (29 : ℤ) ≤ 29 ^ b := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 29) hb
      simpa using this
    dsimp [N]; nlinarith
  have hrowp : p ∣ N ^ 2 + 1 := dvd_trans ⟨p, by ring⟩ hrow
  have hlat : p ∣ (a * r + c * s) - N * (a * s - c * r) := by
    rw [show (a * r + c * s) - N * (a * s - c * r) =
        (a + c * N) * (r - N * s) + (c * s) * (N ^ 2 + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right horient _) (dvd_mul_of_dvd_right hrowp _)
  have hnorm : (a * r + c * s) ^ 2 + (a * s - c * r) ^ 2 = (a ^ 2 + c ^ 2) * p := by
    rw [← hgauss]; ring
  have hne_vec : a * r + c * s ≠ 0 ∨ a * s - c * r ≠ 0 := by
    by_contra h
    push Not at h
    have hmp := hnorm.symm ▸ mul_pos hpos hp
    simp [h.1, h.2] at hmp
  have hF5_ne : F5 N (a * r + c * s) (a * s - c * r) ≠ 0 := F5_ne_zero b _ _ hne_vec
  have hp4_dvd : p ^ 4 ∣ F5 N (a * r + c * s) (a * s - c * r) := by
    rw [← G_5_2_eq_F5]
    exact G_Dr_dvd 5 2 (by omega) N p _ _ hrow hlat
  have hg_dvd : g ∣ F5 N (a * r + c * s) (a * s - c * r) := F5_dvd_gV N _ _ g hgV hg2N
  have hgp4_dvd : g * p ^ 4 ∣ F5 N (a * r + c * s) (a * s - c * r) :=
    (hcop.pow_right : IsCoprime g (p ^ 4)).mul_dvd hg_dvd hp4_dvd
  exact F5_coordinate_gap N p _ _ _ g hN377 hp hpos hg hgp4_dvd hF5_ne hnorm hshort

/-- Certified `F₅` zero-branch control (`t = 78, p = 37033309`): benchmark size `p⁴ ≥ x³`,
with `F₅ = 0`, `F₃ = p²`, `F₇ = p⁶`, and `9 N² |s|⁵ < p⁴`. -/
theorem F5_zero_branch_control :
    let t : ℤ := 78
    let p : ℤ := t ^ 4 + 3 * t ^ 2 + 1
    let N : ℤ := (t ^ 5 + 5 * t ^ 3 + 5 * t) / 2
    let x : ℤ := N / 13
    let r : ℤ := t ^ 2 + 1
    let s : ℤ := -t
    N = 13 * x ∧ p ^ 4 ≥ x ^ 3 ∧ r ^ 2 + s ^ 2 = p ∧
      4 * (N ^ 2 + 1) = p ^ 2 * (t ^ 2 + 4) ∧
      F5 N r s = 0 ∧ F3 N r s = p ^ 2 ∧ F7 N r s = p ^ 6 ∧
      16 * N ^ 2 ≤ p ^ 3 ∧ 9 * N ^ 2 * |s| ^ 5 < p ^ 4 := by
  decide

/-! ## Nonvanishing and the real estimate in odd degrees -/

/-- Lucas polynomial sequence `L_n(t)` with `L_0 = 2`, `L_1 = t`, `L_{n+2} = t L_{n+1} + L_n`. -/
def lucasL (t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | n + 2 => t * lucasL t (n + 1) + lucasL t n

/-- Odd Lucas cofactor `Q_k(t)` with `L_{2k+1}(t) = t * Q_k(t)`. -/
private theorem lucasL_even_odd_structure (t : ℤ) :
    ∀ k : ℕ,
      (∃ A : ℤ, lucasL t (2 * k) = t ^ 2 * A + 2) ∧
      (∃ B : ℤ, lucasL t (2 * k + 1) = t * (t ^ 2 * B + (2 * (k : ℤ) + 1))) := by
  intro k
  induction k with
  | zero =>
    exact ⟨⟨0, by simp [lucasL]⟩, ⟨0, by simp [lucasL]⟩⟩
  | succ m ih =>
    rcases ih with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    have heven : lucasL t (2 * (m + 1)) = t * lucasL t (2 * m + 1) + lucasL t (2 * m) := by
      simp [show 2 * (m + 1) = 2 * m + 2 by omega, lucasL]
    have hA' : ∃ A', lucasL t (2 * (m + 1)) = t ^ 2 * A' + 2 := by
      refine ⟨t ^ 2 * B + (2 * (m : ℤ) + 1) + A, ?_⟩
      rw [heven, hB, hA]; ring
    rcases hA' with ⟨A', hA'eq⟩
    have hodd : lucasL t (2 * (m + 1) + 1) = t * lucasL t (2 * (m + 1)) + lucasL t (2 * m + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, lucasL, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    refine ⟨⟨A', hA'eq⟩, ⟨A' + B, ?_⟩⟩
    rw [hodd, hA'eq, hB]; push_cast; ring

/-- Growth lower bound: for `t ≥ 1`, `lucasL t (2 * k + 1) ≥ t * (t ^ (2 * k) + 1)` for `k ≥ 1`. -/
private theorem lucasL_growth (t : ℤ) (ht : 1 ≤ t) :
    ∀ n : ℕ, t ^ n ≤ lucasL t n ∧ (2 ≤ n → t ^ n + 1 ≤ lucasL t n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => exact ⟨by simp [lucasL], fun h => by omega⟩
    | 1 => exact ⟨by simp [lucasL], fun h => by omega⟩
    | 2 =>
      refine ⟨?_, fun _ => ?_⟩ <;> (simp [lucasL]; nlinarith)
    | k + 3 =>
      have h1 := (ih (k + 2) (by omega)).2 (by omega)
      have h0 := (ih (k + 1) (by omega)).1
      have hstep : lucasL t (k + 3) = t * lucasL t (k + 2) + lucasL t (k + 1) := rfl
      have htp : 0 < t ^ (k + 1) := pow_pos (by omega) (k + 1)
      have hle : t ^ (k + 3) + 1 ≤ lucasL t (k + 3) := by
        rw [hstep, show t ^ (k + 3) = t * t ^ (k + 2) by ring]
        nlinarith
      exact ⟨by linarith, fun _ => hle⟩

/-- Real Binet formula for `lucasL`: for `α + β = t` and `α * β = -1`, `lucasL t n = α^n + β^n`. -/
private theorem lucasL_binet {α β : ℝ} {t : ℤ} (hsum : α + β = t) (hprod : α * β = -1) :
    ∀ n : ℕ, (lucasL t n : ℝ) = α ^ n + β ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [lucasL]; norm_num
    | 1 => simp [lucasL, hsum]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      change ((t * lucasL t (k + 1) + lucasL t k : ℤ) : ℝ) = α ^ (k + 2) + β ^ (k + 2)
      push_cast
      rw [h1, h0, ← hsum]
      calc (α + β) * (α ^ (k + 1) + β ^ (k + 1)) + (α ^ k + β ^ k)
          = α ^ (k + 2) + β ^ (k + 2) + (α * β + 1) * (α ^ k + β ^ k) := by ring
        _ = α ^ (k + 2) + β ^ (k + 2) := by rw [hprod]; ring

/-- Composition identity `L_{a * b}(t) = L_a(L_b(t))` for all odd `a, b` (or odd `b`, any `a`). -/
theorem lucasL_comp_odd (t : ℤ) (a b : ℕ) (hb : Odd b) :
    lucasL t (a * b) = lucasL (lucasL t b) a := by
  set S : ℝ := Real.sqrt ((t : ℝ) ^ 2 + 4)
  have hS2 : S ^ 2 = (t : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  set α : ℝ := ((t : ℝ) + S) / 2
  set β : ℝ := ((t : ℝ) - S) / 2
  have hsum : α + β = (t : ℝ) := by dsimp [α, β]; ring
  have hprod : α * β = -1 := by
    dsimp [α, β]
    calc ((t : ℝ) + S) / 2 * (((t : ℝ) - S) / 2) = ((t : ℝ) ^ 2 - S ^ 2) / 4 := by ring
      _ = ((t : ℝ) ^ 2 - ((t : ℝ) ^ 2 + 4)) / 4 := by rw [hS2]
      _ = -1 := by ring
  have hsum_b : α ^ b + β ^ b = (lucasL t b : ℝ) := (lucasL_binet hsum hprod b).symm
  have hprod_b : α ^ b * β ^ b = -1 := by
    rw [← mul_pow, hprod]
    exact Odd.neg_one_pow hb
  have hreal : (lucasL t (a * b) : ℝ) = (lucasL (lucasL t b) a : ℝ) := by
    rw [lucasL_binet hsum hprod (a * b), lucasL_binet hsum_b hprod_b a, pow_mul', pow_mul']
  exact Int.cast_injective hreal

/-- Elementary 29-adic LTE for odd Lucas cofactors: if `t ≠ 0`, `29 ∣ t`, `m = 29^e * m₀`
(`m₀` odd, `29 ∤ m₀`), and `lucasL t m = t * r`, then `29^(e + 1) ∤ r`. -/
private theorem lucasL_lte_29 :
    ∀ e : ℕ, ∀ t : ℤ, t ≠ 0 → (29 : ℤ) ∣ t → ∀ m₀ : ℕ, Odd m₀ → ¬ (29 ∣ m₀) →
      ∀ r : ℤ, lucasL t (29 ^ e * m₀) = t * r → ¬ ((29 : ℤ) ^ (e + 1) ∣ r) := by
  intro e
  induction e with
  | zero =>
    intro t ht h29t m₀ hm₀ hndvd r hr hdiv
    simp only [pow_zero, one_mul, zero_add, pow_one] at hr hdiv
    rcases hm₀ with ⟨k, rfl⟩
    rcases (lucasL_even_odd_structure t k).2 with ⟨B, hB⟩
    have hreq : r = t ^ 2 * B + (2 * (k : ℤ) + 1) := mul_left_cancel₀ ht (hr.symm.trans hB)
    rw [hreq] at hdiv
    have h29t2 : (29 : ℤ) ∣ t ^ 2 * B := dvd_mul_of_dvd_left (dvd_trans h29t ⟨t, by ring⟩) B
    have h29m : (29 : ℤ) ∣ 2 * (k : ℤ) + 1 := (dvd_add_right h29t2).mp hdiv
    have hnat : 29 ∣ 2 * k + 1 := by
      have := Int.natCast_dvd_natCast.mp (by exact_mod_cast h29m : ((29 : ℕ) : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ))
      exact this
    exact hndvd hnat
  | succ e' ih =>
    intro t ht h29t m₀ hm₀ hndvd r hr hdiv
    have hodd_sub : Odd (29 ^ e' * m₀) := (Odd.pow (by decide : Odd 29)).mul hm₀
    have hcomp : lucasL t (29 ^ (e' + 1) * m₀) = lucasL (lucasL t (29 ^ e' * m₀)) 29 := by
      rw [show 29 ^ (e' + 1) * m₀ = 29 * (29 ^ e' * m₀) by ring]
      exact lucasL_comp_odd t 29 (29 ^ e' * m₀) hodd_sub
    rcases hodd_sub with ⟨k₁, hk₁⟩
    rcases (lucasL_even_odd_structure t k₁).2 with ⟨B₁, hB₁⟩
    set r₁ : ℤ := t ^ 2 * B₁ + (2 * (k₁ : ℤ) + 1)
    have ht₁ : lucasL t (29 ^ e' * m₀) = t * r₁ := by rw [hk₁]; exact hB₁
    set t₁ : ℤ := lucasL t (29 ^ e' * m₀)
    rcases (lucasL_even_odd_structure t₁ 14).2 with ⟨B₂, hB₂⟩
    have h29eq : lucasL t₁ 29 = t₁ * (t₁ ^ 2 * B₂ + 29) := by
      simpa using hB₂
    have h29_t₁ : (29 : ℤ) ∣ t₁ := by
      rw [ht₁]; exact dvd_mul_of_dvd_left h29t r₁
    rcases h29_t₁ with ⟨u₁, hu₁⟩
    set q : ℤ := 29 * u₁ ^ 2 * B₂ + 1
    have hfac : t₁ ^ 2 * B₂ + 29 = 29 * q := by rw [hu₁]; dsimp [q]; ring
    have hr_eq : r = r₁ * (29 * q) := by
      apply mul_left_cancel₀ ht
      calc t * r = lucasL t (29 ^ (e' + 1) * m₀) := hr.symm
        _ = lucasL t₁ 29 := hcomp
        _ = t₁ * (t₁ ^ 2 * B₂ + 29) := h29eq
        _ = (t * r₁) * (29 * q) := by rw [hfac, ht₁]
        _ = t * (r₁ * (29 * q)) := by ring
    rw [hr_eq] at hdiv
    have hdiv1 : (29 : ℤ) ^ (e' + 1) ∣ r₁ * q := by
      have hre : (29 : ℤ) ^ (e' + 1 + 1) = 29 * (29 : ℤ) ^ (e' + 1) := by ring
      have hre2 : r₁ * (29 * q) = 29 * (r₁ * q) := by ring
      rw [hre, hre2] at hdiv
      exact (mul_dvd_mul_iff_left (by norm_num : (29 : ℤ) ≠ 0)).mp hdiv
    have hcop_q : IsCoprime ((29 : ℤ) ^ (e' + 1)) q := by
      have h1 : IsCoprime (29 : ℤ) q := by
        refine ⟨-u₁ ^ 2 * B₂, 1, ?_⟩
        dsimp [q]; ring
      exact h1.pow_left
    have hdiv_r₁ : (29 : ℤ) ^ (e' + 1) ∣ r₁ := hcop_q.dvd_of_dvd_mul_right hdiv1
    exact ih t ht h29t m₀ hm₀ hndvd r₁ ht₁ hdiv_r₁

/-! ### Modular Periodicity Obstructions for `t ∈ {1, 2, 13, 26}` -/

private def lucasMod (m : ℕ) (t : ZMod m) : ℕ → ZMod m
  | 0 => 2
  | 1 => t
  | n + 2 => t * lucasMod m t (n + 1) + lucasMod m t n

private theorem lucasL_cast_zmod (m : ℕ) (t : ℤ) :
    ∀ n : ℕ, (lucasL t n : ZMod m) = lucasMod m (t : ZMod m) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp [lucasL, lucasMod]
    | 1 => simp [lucasL, lucasMod]
    | k + 2 =>
      change ((t * lucasL t (k + 1) + lucasL t k : ℤ) : ZMod m) =
        (t : ZMod m) * lucasMod m (t : ZMod m) (k + 1) + lucasMod m (t : ZMod m) k
      push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]

private theorem lucasMod_periodic (m P : ℕ) (t : ZMod m)
    (h0 : lucasMod m t P = 2) (h1 : lucasMod m t (P + 1) = t) :
    ∀ n : ℕ, lucasMod m t (n + P) = lucasMod m t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simpa [lucasMod] using h0
    | 1 => simpa [lucasMod, Nat.add_comm] using h1
    | k + 2 =>
      have hstep : k + 2 + P = (k + P) + 2 := by omega
      rw [hstep]
      simp only [lucasMod]
      rw [show k + P + 1 = (k + 1) + P by omega, ih (k + 1) (by omega), ih k (by omega)]

private theorem lucasMod_mod_period (m P : ℕ) (hP : 0 < P) (t : ZMod m)
    (h0 : lucasMod m t P = 2) (h1 : lucasMod m t (P + 1) = t) :
    ∀ n : ℕ, lucasMod m t n = lucasMod m t (n % P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h d ih =>
    by_cases hlt : d < P
    · rw [Nat.mod_eq_of_lt hlt]
    · push Not at hlt
      have hsub : d = (d - P) + P := by omega
      nth_rw 1 [hsub]
      rw [lucasMod_periodic m P t h0 h1 (d - P), ih (d - P) (by omega)]
      congr 1
      have hmod := Nat.add_mod_right (d - P) P
      rw [← hsub] at hmod
      exact hmod.symm

private theorem lucasMod_t1_m4_check :
    lucasMod 4 1 6 = 2 ∧ lucasMod 4 1 7 = 1 ∧
      ∀ r : Fin 6, r.1 % 2 = 1 → lucasMod 4 1 r.1 ≠ 2 := by decide

private theorem lucasMod_t2_m13_check :
    lucasMod 13 2 28 = 2 ∧ lucasMod 13 2 29 = 2 ∧
      ∀ r : Fin 28, r.1 % 2 = 1 → lucasMod 13 2 r.1 ≠ 0 := by decide

private theorem lucasMod_t26_m29_check :
    lucasMod 29 26 28 = 2 ∧ lucasMod 29 26 29 = 26 ∧
      ∀ r : Fin 28, r.1 % 2 = 1 → lucasMod 29 26 r.1 ≠ 0 := by decide

theorem lucasL_odd_ne_benchmark (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) (t : ℤ) (ht : 1 ≤ t) :
    lucasL t (2 * k + 1) ≠ 26 * 29 ^ b := by
  intro heq
  -- Factor `2 * k + 1 = 29 ^ e * m₀` with `¬ (29 ∣ m₀)` and `Odd m₀`
  have hfac_nat : ∀ n : ℕ, 0 < n → ∃ e m₀ : ℕ, n = 29 ^ e * m₀ ∧ ¬ (29 ∣ m₀) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h d ih =>
      intro hd
      by_cases h29 : 29 ∣ d
      · rcases h29 with ⟨d', rfl⟩
        have hd' : 0 < d' := by omega
        obtain ⟨e, m₀, hm, hnd⟩ := ih d' (by omega) hd'
        exact ⟨e + 1, m₀, by rw [hm]; ring, hnd⟩
      · exact ⟨0, d, by simp, h29⟩
  obtain ⟨e, m₀, hm_eq, hm_ndvd⟩ := hfac_nat (2 * k + 1) (by omega)
  have hm₀_odd : Odd m₀ := by
    have hprod_odd : Odd (29 ^ e * m₀) := by rw [← hm_eq]; exact ⟨k, rfl⟩
    exact (Nat.odd_mul.mp hprod_odd).2
  rcases (lucasL_even_odd_structure t k).2 with ⟨B, hB⟩
  set r : ℤ := t ^ 2 * B + (2 * (k : ℤ) + 1)
  have htr : lucasL t (2 * k + 1) = t * r := hB
  -- Rule out `29 ∣ t` via elementary 29-adic LTE + growth
  have ht_ndvd29 : ¬ ((29 : ℤ) ∣ t) := by
    intro h29t
    have hlte := lucasL_lte_29 e t (by omega) h29t m₀ hm₀_odd hm_ndvd r (by rw [← hm_eq]; exact htr)
    have hr_dvd_full : r ∣ 26 * 29 ^ b := ⟨t, by rw [← heq, htr, mul_comm]⟩
    -- Since `r ∣ 26 * 29^b` and `29^(e+1) ∤ r`, `r ∣ 26 * 29^e`
    have hr_dvd_cap : r ∣ 26 * 29 ^ e := by
      by_cases hbe : b ≤ e
      · exact dvd_trans hr_dvd_full (mul_dvd_mul_left 26 (pow_dvd_pow 29 hbe))
      · push Not at hbe
        -- Pull out all factors of `29` from `r` up to `e`
        have hr_pos : 0 < r := by
          have : 0 < t * r := by rw [← htr, heq]; positivity
          nlinarith
        obtain ⟨e_r, r₀, hr₀_eq, hr₀_ndvd⟩ := hfac_nat r.natAbs (Int.natAbs_pos.mpr hr_pos.ne')
        have hr_int : r = (29 : ℤ) ^ e_r * (r₀ : ℤ) := by
          rw [← Int.natAbs_of_nonneg hr_pos.le, hr₀_eq]
          push_cast; rfl
        have her_le : e_r ≤ e := by
          by_contra hgt
          push Not at hgt
          apply hlte
          rw [hr_int]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (29 : ℤ) hgt) _
        have hr₀_dvd26 : (r₀ : ℤ) ∣ 26 := by
          have h1 : (r₀ : ℤ) ∣ 26 * (29 : ℤ) ^ b := dvd_trans ⟨(29 : ℤ) ^ e_r, by rw [hr_int]; ring⟩ hr_dvd_full
          have hcop : IsCoprime (r₀ : ℤ) ((29 : ℤ) ^ b) := by
            have h1' : IsCoprime (r₀ : ℤ) 29 := by
              have hgp : Nat.Coprime r₀ 29 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hr₀_ndvd).symm
              exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd]; simpa using hgp)
            exact h1'.pow_right
          exact hcop.dvd_of_dvd_mul_right h1
        rw [hr_int, mul_comm (26 : ℤ)]
        exact mul_dvd_mul (pow_dvd_pow (29 : ℤ) her_le) hr₀_dvd26
    have hr_pos : 0 < r := by
      have : 0 < t * r := by rw [← htr, heq]; positivity
      nlinarith
    have hr_le : r ≤ 26 * 29 ^ e := Int.le_of_dvd (by positivity) hr_dvd_cap
    -- Lower bound: `t * r = L_{2k+1}(t) ≥ t^(2k+1) + 1`, so `r > t^(2k) ≥ 29^(2k)`
    have hgrow := (lucasL_growth t ht (2 * k + 1)).2 (by omega)
    rw [htr] at hgrow
    have hr_gt : t ^ (2 * k) < r := by
      have hre : t ^ (2 * k + 1) = t * t ^ (2 * k) := by ring
      rw [hre] at hgrow
      nlinarith
    have ht29 : 29 ≤ t := Int.le_of_dvd (by omega) h29t
    have h29_2k : (29 : ℤ) ^ (2 * k) ≤ t ^ (2 * k) := pow_le_pow_left₀ (by norm_num) ht29 (2 * k)
    have h2k_ge : e + 2 ≤ 2 * k := by
      cases e with
      | zero => omega
      | succ e' =>
        have hpow_ge : ∀ m : ℕ, m + 4 ≤ 29 ^ (m + 1) := by
          intro m
          induction m with
          | zero => norm_num
          | succ m' ihm =>
            have : 29 ^ (m' + 2) = 29 * 29 ^ (m' + 1) := by ring
            omega
        have hm0_pos : 1 ≤ m₀ := by
          rcases hm₀_odd with ⟨u, rfl⟩; omega
        have h2k1 : 29 ^ (e' + 1) ≤ 2 * k + 1 := by
          rw [hm_eq]; exact Nat.le_mul_of_pos_right _ hm0_pos
        have h3 : e' + 4 ≤ 2 * k + 1 := le_trans (hpow_ge e') h2k1
        omega
    have hbig : 26 * (29 : ℤ) ^ e < (29 : ℤ) ^ (2 * k) := by
      have h1 : (29 : ℤ) ^ (e + 2) ≤ (29 : ℤ) ^ (2 * k) :=
        pow_le_pow_right₀ (by norm_num) h2k_ge
      have h2 : (29 : ℤ) ^ (e + 2) = 841 * (29 : ℤ) ^ e := by ring
      have h3 : (0 : ℤ) < (29 : ℤ) ^ e := by positivity
      linarith
    linarith
  -- Since `29 ∤ t` and `t ∣ 26 * 29^b`, we have `t ∣ 26`, so `t ∈ {1, 2, 13, 26}`
  have ht_dvd26 : t ∣ 26 := by
    have ht_dvd_full : t ∣ 26 * 29 ^ b := ⟨r, by rw [← heq, htr]⟩
    have hcop : IsCoprime t ((29 : ℤ) ^ b) := by
      have h1 : IsCoprime t 29 := by
        have hnd : ¬ (29 ∣ t.natAbs) := by
          intro h; exact ht_ndvd29 (Int.natAbs_dvd_natAbs.mp (by simpa using h))
        have hgp : Nat.Coprime t.natAbs 29 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hnd).symm
        exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd]; exact hgp)
      exact h1.pow_right
    exact hcop.dvd_of_dvd_mul_right ht_dvd_full
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 13 ∨ t = 26 := by
    have hnat : t.natAbs ∣ 26 := Int.natAbs_dvd_natAbs.mpr ht_dvd26
    have hle : t ≤ 26 := Int.le_of_dvd (by norm_num) ht_dvd26
    have : t.natAbs = 1 ∨ t.natAbs = 2 ∨ t.natAbs = 13 ∨ t.natAbs = 26 := by
      have : t.natAbs ≤ 26 := by omega
      have : ∀ x : ℕ, x ≤ 26 → x ∣ 26 → x = 1 ∨ x = 2 ∨ x = 13 ∨ x = 26 := by decide
      exact this t.natAbs (by omega) hnat
    omega
  rcases ht_cases with rfl | rfl | rfl | rfl
  · -- `t = 1`: mod 4 contradiction (`26 * 29^b ≡ 2 mod 4`)
    have hmod := congrArg (fun z : ℤ => (z : ZMod 4)) heq
    rw [lucasL_cast_zmod 4 1 (2 * k + 1)] at hmod
    have hrhs : ((26 * 29 ^ b : ℤ) : ZMod 4) = 2 := by
      push_cast
      rw [show (29 : ZMod 4) = 1 by decide, one_pow, mul_one]
      decide
    rw [hrhs, show ((1 : ℤ) : ZMod 4) = 1 by rfl,
      lucasMod_mod_period 4 6 (by norm_num) 1 lucasMod_t1_m4_check.1 lucasMod_t1_m4_check.2.1] at hmod
    have hodd_rem : (2 * k + 1) % 6 % 2 = 1 := by omega
    exact lucasMod_t1_m4_check.2.2 ⟨(2 * k + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ hodd_rem hmod
  · -- `t = 2`: mod 13 contradiction (`13 ∣ 26 * 29^b`)
    have hmod := congrArg (fun z : ℤ => (z : ZMod 13)) heq
    rw [lucasL_cast_zmod 13 2 (2 * k + 1)] at hmod
    have hrhs : ((26 * 29 ^ b : ℤ) : ZMod 13) = 0 := by
      push_cast
      rw [show (26 : ZMod 13) = 0 by decide, zero_mul]
    rw [hrhs, show ((2 : ℤ) : ZMod 13) = 2 by rfl,
      lucasMod_mod_period 13 28 (by norm_num) 2 lucasMod_t2_m13_check.1 lucasMod_t2_m13_check.2.1] at hmod
    have hodd_rem : (2 * k + 1) % 28 % 2 = 1 := by omega
    exact lucasMod_t2_m13_check.2.2 ⟨(2 * k + 1) % 28, Nat.mod_lt _ (by norm_num)⟩ hodd_rem hmod
  · -- `t = 13`: mod 4 contradiction (same as `t = 1` since `13 ≡ 1 mod 4`)
    have hmod := congrArg (fun z : ℤ => (z : ZMod 4)) heq
    rw [lucasL_cast_zmod 4 13 (2 * k + 1)] at hmod
    have hrhs : ((26 * 29 ^ b : ℤ) : ZMod 4) = 2 := by
      push_cast
      rw [show (29 : ZMod 4) = 1 by decide, one_pow, mul_one]
      decide
    rw [hrhs, show ((13 : ℤ) : ZMod 4) = 1 by decide,
      lucasMod_mod_period 4 6 (by norm_num) 1 lucasMod_t1_m4_check.1 lucasMod_t1_m4_check.2.1] at hmod
    have hodd_rem : (2 * k + 1) % 6 % 2 = 1 := by omega
    exact lucasMod_t1_m4_check.2.2 ⟨(2 * k + 1) % 6, Nat.mod_lt _ (by norm_num)⟩ hodd_rem hmod
  · -- `t = 26`: mod 29 contradiction (`29 ∣ 26 * 29^b` since `b ≥ 1`)
    have hmod := congrArg (fun z : ℤ => (z : ZMod 29)) heq
    rw [lucasL_cast_zmod 29 26 (2 * k + 1)] at hmod
    have hrhs : ((26 * 29 ^ b : ℤ) : ZMod 29) = 0 := by
      push_cast
      rw [show (29 : ZMod 29) = 0 by decide, zero_pow (by omega), mul_zero]
    rw [hrhs, show ((26 : ℤ) : ZMod 29) = 26 by decide,
      lucasMod_mod_period 29 28 (by norm_num) 26 lucasMod_t26_m29_check.1 lucasMod_t26_m29_check.2.1] at hmod
    have hodd_rem : (2 * k + 1) % 28 % 2 = 1 := by omega
    exact lucasMod_t26_m29_check.2.2 ⟨(2 * k + 1) % 28, Nat.mod_lt _ (by norm_num)⟩ hodd_rem hmod

/-! ### Nonvanishing of the odd-degree forms -/

private noncomputable def lucasPoly : ℕ → Polynomial ℤ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * lucasPoly (n + 1) + lucasPoly n

private theorem lucasPoly_eval_int (t : ℤ) :
    ∀ n : ℕ, Polynomial.eval t (lucasPoly n) = lucasL t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp [lucasPoly, lucasL]
    | 1 => simp [lucasPoly, lucasL]
    | k + 2 =>
      change Polynomial.eval t (Polynomial.X * lucasPoly (k + 1) + lucasPoly k) =
        t * lucasL t (k + 1) + lucasL t k
      simp [ih (k + 1) (by omega), ih k (by omega)]

private theorem lucasPoly_monic_deg :
    ∀ n : ℕ, 1 ≤ n → (lucasPoly n).Monic ∧ (lucasPoly n).natDegree = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    match d with
    | 0 => omega
    | 1 => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    | 2 =>
      have h2 : lucasPoly 2 = Polynomial.X ^ 2 + Polynomial.C 2 := by
        simp [lucasPoly, sq]
      rw [h2]
      refine ⟨?_, ?_⟩
      · exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
          (by rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide))
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 2
        · simp
    | k + 3 =>
      have ⟨hm1, hd1⟩ := ih (k + 2) (by omega) (by omega)
      have ⟨_, hd0⟩ := ih (k + 1) (by omega) (by omega)
      have hmul_monic : (Polynomial.X * lucasPoly (k + 2)).Monic :=
        Polynomial.monic_X.mul hm1
      have hmul_deg : (Polynomial.X * lucasPoly (k + 2)).natDegree = k + 3 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1]
        omega
      have hlt : (lucasPoly (k + 1)).degree < (Polynomial.X * lucasPoly (k + 2)).degree := by
        rw [Polynomial.degree_eq_natDegree hmul_monic.ne_zero, hmul_deg]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by rw [hd0]; exact_mod_cast (by omega : k + 1 < k + 3))
      change (Polynomial.X * lucasPoly (k + 2) + lucasPoly (k + 1)).Monic ∧
        (Polynomial.X * lucasPoly (k + 2) + lucasPoly (k + 1)).natDegree = k + 3
      refine ⟨hmul_monic.add_of_left hlt, ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hmul_deg]

/-- Rational arithmetic in `ℚ[ω]` (`ω² = N² + 1`) to extract the exact rational trace `t = η - 1/η`. -/
private def qwMul (N : ℚ) (x y : ℚ × ℚ) : ℚ × ℚ :=
  (x.1 * y.1 + (N ^ 2 + 1) * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def qwPow (N : ℚ) (x : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => qwMul N x (qwPow N x n)

private def qwConj (x : ℚ × ℚ) : ℚ × ℚ := (x.1, -x.2)

private theorem qwMul_comm (N : ℚ) (x y : ℚ × ℚ) : qwMul N x y = qwMul N y x := by
  ext <;> dsimp [qwMul] <;> ring

private theorem qwMul_assoc (N : ℚ) (x y z : ℚ × ℚ) :
    qwMul N (qwMul N x y) z = qwMul N x (qwMul N y z) := by
  ext <;> dsimp [qwMul] <;> ring

private theorem qwMul_one_left (N : ℚ) (x : ℚ × ℚ) : qwMul N (1, 0) x = x := by
  ext <;> dsimp [qwMul] <;> ring

private theorem qwConj_mul (N : ℚ) (x y : ℚ × ℚ) :
    qwConj (qwMul N x y) = qwMul N (qwConj x) (qwConj y) := by
  ext <;> dsimp [qwConj, qwMul] <;> ring

private theorem qwConj_pow (N : ℚ) (x : ℚ × ℚ) :
    ∀ n : ℕ, qwConj (qwPow N x n) = qwPow N (qwConj x) n := by
  intro n; induction n with
  | zero => ext <;> simp [qwPow, qwConj]
  | succ k ih => simp [qwPow, qwConj_mul, ih]

private theorem qwPow_mul (N : ℚ) (x y : ℚ × ℚ) :
    ∀ n : ℕ, qwPow N (qwMul N x y) n = qwMul N (qwPow N x n) (qwPow N y n) := by
  intro n; induction n with
  | zero => simp [qwPow, qwMul_one_left]
  | succ k ih =>
    simp only [qwPow, ih]
    ext <;> dsimp [qwMul] <;> ring

private theorem qwPow_add (N : ℚ) (x : ℚ × ℚ) (a b : ℕ) :
    qwPow N x (a + b) = qwMul N (qwPow N x a) (qwPow N x b) := by
  induction a with
  | zero => simp [qwPow, qwMul_one_left]
  | succ a' ih =>
    rw [Nat.succ_add, qwPow, ih, qwPow, qwMul_assoc]

private theorem zwPow_cast_qwPow (N : ℤ) (x : ℤ × ℤ) :
    ∀ n : ℕ, (((zwPow N x n).1 : ℚ), ((zwPow N x n).2 : ℚ)) = qwPow (N : ℚ) (x.1, x.2) n := by
  intro n; induction n with
  | zero => simp [zwPow, qwPow]
  | succ k ih =>
    have h1 : ((zwPow N x k).1 : ℚ) = (qwPow (N : ℚ) (x.1, x.2) k).1 := congrArg Prod.fst ih
    have h2 : ((zwPow N x k).2 : ℚ) = (qwPow (N : ℚ) (x.1, x.2) k).2 := congrArg Prod.snd ih
    ext <;> simp [zwPow, qwPow, zwMul, qwMul, h1, h2]

private theorem qw_lucas_trace (N : ℚ) (η : ℚ × ℚ) (hnorm : qwMul N η (qwConj η) = (-1, 0)) :
    ∀ n : ℕ,
      (qwPow N η n).1 + (qwPow N (qwConj η) n).1 =
        Polynomial.aeval (2 * η.1) (lucasPoly n) := by
  intro n
  have h1 : (qwMul N η (qwConj η)).1 = -1 := congrArg Prod.fst hnorm
  have hη_sq : η.1 ^ 2 - (N ^ 2 + 1) * η.2 ^ 2 = -1 := by
    dsimp [qwMul, qwConj] at h1; linarith
  induction n using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp only [qwPow, lucasPoly, map_ofNat]; norm_num
    | 1 => simp [qwPow, qwMul, qwConj, lucasPoly]; ring
    | k + 2 =>
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      have hconj_eq : ∀ m, (qwPow N (qwConj η) m).1 = (qwPow N η m).1 ∧
          (qwPow N (qwConj η) m).2 = -(qwPow N η m).2 := by
        intro m; rw [← qwConj_pow]; exact ⟨rfl, rfl⟩
      have hc1 := hconj_eq (k + 1)
      have hc0 := hconj_eq k
      have hrec : (qwPow N η (k + 2)).1 =
          (2 * η.1) * (qwPow N η (k + 1)).1 + (qwPow N η k).1 := by
        have hp2 : qwPow N η (k + 2) = qwMul N (qwMul N η η) (qwPow N η k) := by
          simp only [qwPow, qwMul_assoc]
        have hp1 : qwPow N η (k + 1) = qwMul N η (qwPow N η k) := rfl
        have hstep1 := congrArg Prod.fst hp2
        have hstep2 := congrArg Prod.fst hp1
        dsimp [qwMul] at hstep1 hstep2
        linear_combination hstep1 - 2 * η.1 * hstep2 - (qwPow N η k).1 * hη_sq
      have hrec_c : (qwPow N (qwConj η) (k + 2)).1 =
          (2 * η.1) * (qwPow N (qwConj η) (k + 1)).1 + (qwPow N (qwConj η) k).1 := by
        rw [(hconj_eq (k + 2)).1, hc1.1, hc0.1]; exact hrec
      change (qwPow N η (k + 2)).1 + (qwPow N (qwConj η) (k + 2)).1 =
        Polynomial.aeval (2 * η.1) (Polynomial.X * lucasPoly (k + 1) + lucasPoly k)
      simp only [map_add, map_mul, Polynomial.aeval_X]
      rw [hrec, hrec_c, ← hk1, ← hk0]; ring

private theorem pell_N_pos_snd (N : ℤ) (hN : 1 ≤ N) :
    ∀ k : ℕ, 1 ≤ k → 0 < (zwPow N (N, 1) k).1 ∧ 0 < (zwPow N (N, 1) k).2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [zwPow, zwMul]; omega
    | succ m' =>
      have ⟨h1, h2⟩ := ih (by omega)
      rw [zwPow, zwMul]
      refine ⟨by nlinarith, by nlinarith⟩

/-- Nonvanishing of `G_{2k+1, k}` for all `k ≥ 1, b ≥ 1`. -/
theorem G_2k1_k_ne_zero (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) (U V : ℤ) (hne : U ≠ 0 ∨ V ≠ 0) :
    G_Dr (2 * k + 1) k (13 * 29 ^ b) U V ≠ 0 := by
  intro hzero
  set N : ℤ := 13 * 29 ^ b
  have hN1 : 1 ≤ N := by
    have : (1 : ℤ) ≤ 29 ^ b := one_le_pow₀ (by norm_num)
    dsimp [N]; nlinarith
  -- Step 1: `V ≠ 0`
  have hV_ne : V ≠ 0 := by
    intro hV0
    have hU_ne : U ≠ 0 := hne.resolve_right (not_not.mpr hV0)
    have hlin : ∀ d : ℕ, zwPow N (U, 0) d = (U ^ d, 0) := by
      intro d; induction d with
      | zero => simp [zwPow]
      | succ d' ih => simp [zwPow, zwMul, ih, pow_succ']
    unfold G_Dr at hzero
    rw [hV0, mul_zero, sub_zero, hlin, zwMul] at hzero
    simp only [mul_zero, zero_add] at hzero
    have hsnd : 0 < (zwPow N (N, 1) k).2 := (pell_N_pos_snd N hN1 k hk).2
    have hU_pow : U ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hU_ne
    exact (mul_ne_zero hsnd.ne' hU_pow) hzero
  -- Step 2: Norm `(U - N*V)^2 - (N^2 + 1) * V^2 ≠ 0` in `ℚ`
  have hnorm_ne : ((U - N * V : ℤ) : ℚ) ^ 2 - ((N : ℚ) ^ 2 + 1) * (V : ℚ) ^ 2 ≠ 0 := by
    intro h0
    have hint : (U - N * V) ^ 2 = (N ^ 2 + 1) * V ^ 2 := by
      exact_mod_cast (sub_eq_zero.mp h0)
    have hdiv : V ^ 2 ∣ (U - N * V) ^ 2 := ⟨N ^ 2 + 1, by linarith⟩
    have hV_dvd : V ∣ U - N * V := by
      have hn : V.natAbs ^ 2 ∣ (U - N * V).natAbs ^ 2 := by
        rw [← Int.natAbs_pow, ← Int.natAbs_pow]; exact Int.natAbs_dvd_natAbs.mpr hdiv
      exact Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hn)
    rcases hV_dvd with ⟨m, hm⟩
    have hm2 : m ^ 2 = N ^ 2 + 1 := by
      have hV2ne : V ^ 2 ≠ 0 := pow_ne_zero 2 hV_ne
      have : V ^ 2 * m ^ 2 = V ^ 2 * (N ^ 2 + 1) := by
        calc V ^ 2 * m ^ 2 = (V * m) ^ 2 := by ring
          _ = (U - N * V) ^ 2 := by rw [← hm]
          _ = (N ^ 2 + 1) * V ^ 2 := hint
          _ = V ^ 2 * (N ^ 2 + 1) := by ring
      exact mul_left_cancel₀ hV2ne this
    have habs : |m| ^ 2 = N ^ 2 + 1 := by rw [sq_abs]; exact hm2
    have hgt : N < |m| := by nlinarith [abs_nonneg m]
    have hlt : |m| < N + 1 := by nlinarith [abs_nonneg m]
    omega
  -- Step 3: Build `η ∈ ℚ[ω]` with `η * conj(η) = -1` and `η^(2k+1) = (N, 1)`
  set Nq : ℚ := (N : ℚ)
  set eps : ℚ × ℚ := (Nq, 1)
  set lin : ℚ × ℚ := ((U - N * V : ℤ), (V : ℤ))
  set den : ℚ := lin.1 ^ 2 - (Nq ^ 2 + 1) * lin.2 ^ 2
  have hden_ne : den ≠ 0 := hnorm_ne
  set lin_inv : ℚ × ℚ := (lin.1 / den, lin.2 / den)
  have hlin_inv_eq : qwMul Nq (qwConj lin) lin_inv = (1, 0) := by
    ext <;> dsimp [qwMul, qwConj, lin_inv] <;> field_simp [hden_ne] <;> dsimp [den] <;> ring
  set w : ℚ × ℚ := qwMul Nq lin lin_inv
  have hw_norm : qwMul Nq w (qwConj w) = (1, 0) := by
    have hlin_conj : qwMul Nq lin (qwConj lin) = (den, 0) := by
      ext <;> dsimp [qwMul, qwConj, den] <;> ring
    have hinv_conj : qwMul Nq lin_inv (qwConj lin_inv) = (1 / den, 0) := by
      ext <;> dsimp [qwMul, qwConj, lin_inv] <;> field_simp [hden_ne] <;> dsimp [den] <;> ring
    dsimp [w]
    rw [qwConj_mul]
    have hre : qwMul Nq (qwMul Nq lin lin_inv) (qwMul Nq (qwConj lin) (qwConj lin_inv)) =
        qwMul Nq (qwMul Nq lin (qwConj lin)) (qwMul Nq lin_inv (qwConj lin_inv)) := by
      ext <;> dsimp [qwMul] <;> ring
    rw [hre, hlin_conj, hinv_conj]
    ext <;> dsimp [qwMul] <;> field_simp [hden_ne] <;> ring
  set sgn : ℚ := (-1 : ℚ) ^ k
  have hsgn2 : sgn * sgn = 1 := by dsimp [sgn]; rw [← mul_pow]; norm_num
  set η : ℚ × ℚ := qwMul Nq (sgn, 0) (qwMul Nq eps w)
  have heps_norm : qwMul Nq eps (qwConj eps) = (-1, 0) := by
    ext <;> dsimp [qwMul, qwConj, eps] <;> ring
  have hη_norm : qwMul Nq η (qwConj η) = (-1, 0) := by
    dsimp [η]
    rw [qwConj_mul, qwConj_mul]
    have hre : qwMul Nq (qwMul Nq (sgn, 0) (qwMul Nq eps w))
        (qwMul Nq (qwConj (sgn, 0)) (qwMul Nq (qwConj eps) (qwConj w))) =
        qwMul Nq (qwMul Nq (sgn, 0) (qwConj (sgn, 0)))
          (qwMul Nq (qwMul Nq eps (qwConj eps)) (qwMul Nq w (qwConj w))) := by
      ext <;> dsimp [qwMul] <;> ring
    rw [hre, heps_norm, hw_norm]
    ext <;> dsimp [qwMul, qwConj] <;> linarith [hsgn2]
  -- From `G_{2k+1, k} = 0`, `eps^k * lin^(2k+1)` equals its conjugate `conj(eps)^k * conj(lin)^(2k+1)`
  have hsym : qwMul Nq (qwPow Nq eps k) (qwPow Nq lin (2 * k + 1)) =
      qwMul Nq (qwPow Nq (qwConj eps) k) (qwPow Nq (qwConj lin) (2 * k + 1)) := by
    have hcast : (qwMul Nq (qwPow Nq eps k) (qwPow Nq lin (2 * k + 1))).2 = 0 := by
      have h1 := zwPow_cast_qwPow N (N, 1) k
      have h2 := zwPow_cast_qwPow N (U - N * V, V) (2 * k + 1)
      have hz' : ((G_Dr (2 * k + 1) k N U V : ℤ) : ℚ) = 0 := by exact_mod_cast hzero
      unfold G_Dr zwMul at hz'
      push_cast at hz'
      have h1a : ((zwPow N (N, 1) k).1 : ℚ) = (qwPow Nq eps k).1 := congrArg Prod.fst h1
      have h1b : ((zwPow N (N, 1) k).2 : ℚ) = (qwPow Nq eps k).2 := congrArg Prod.snd h1
      have h2a : ((zwPow N (U - N * V, V) (2 * k + 1)).1 : ℚ) = (qwPow Nq lin (2 * k + 1)).1 :=
        congrArg Prod.fst h2
      have h2b : ((zwPow N (U - N * V, V) (2 * k + 1)).2 : ℚ) = (qwPow Nq lin (2 * k + 1)).2 :=
        congrArg Prod.snd h2
      change (qwPow Nq eps k).1 * (qwPow Nq lin (2 * k + 1)).2 +
        (qwPow Nq eps k).2 * (qwPow Nq lin (2 * k + 1)).1 = 0
      rw [← h1a, ← h1b, ← h2a, ← h2b]
      exact hz'
    have hself : qwConj (qwMul Nq (qwPow Nq eps k) (qwPow Nq lin (2 * k + 1))) =
        qwMul Nq (qwPow Nq eps k) (qwPow Nq lin (2 * k + 1)) := by
      ext
      · rfl
      · dsimp [qwConj]; linarith
    rw [qwConj_mul, qwConj_pow, qwConj_pow] at hself
    exact hself.symm
  -- Multiply by `lin_inv^(2k+1)` and `eps^(k+1)` and `(sgn, 0)^(2k+1)` to get `η^(2k+1) = eps`
  have hη_pow : qwPow Nq η (2 * k + 1) = eps := by
    have hsgn_pow : qwPow Nq (sgn, 0) (2 * k + 1) = (sgn, 0) := by
      have hgen : ∀ n : ℕ, qwPow Nq (sgn, 0) n = (sgn ^ n, 0) := by
        intro n; induction n with
        | zero => simp [qwPow]
        | succ m ih => simp [qwPow, qwMul, ih, pow_succ']
      rw [hgen]
      ext
      · dsimp [sgn]
        rw [← pow_mul, show k * (2 * k + 1) = 2 * (k * k) + k by ring, pow_add, pow_mul]
        norm_num
      · rfl
    have heps_mul_conj : qwMul Nq (qwPow Nq eps k) (qwPow Nq (qwConj eps) k) = (sgn, 0) := by
      rw [← qwPow_mul, heps_norm]
      have hgen : ∀ n : ℕ, qwPow Nq (-1, 0) n = ((-1 : ℚ) ^ n, 0) := by
        intro n; induction n with
        | zero => simp [qwPow]
        | succ m ih => simp [qwPow, qwMul, ih, pow_succ']
      exact hgen k
    have hw_pow : qwPow Nq w (2 * k + 1) =
        qwMul Nq (qwPow Nq lin (2 * k + 1)) (qwPow Nq lin_inv (2 * k + 1)) :=
      qwPow_mul Nq lin lin_inv (2 * k + 1)
    have hlin_cancel : qwMul Nq (qwPow Nq (qwConj lin) (2 * k + 1)) (qwPow Nq lin_inv (2 * k + 1)) = (1, 0) := by
      rw [← qwPow_mul, hlin_inv_eq]
      have hgen : ∀ n : ℕ, qwPow Nq (1, 0) n = (1, 0) := by
        intro n; induction n with
        | zero => simp [qwPow]
        | succ m ih => simp [qwPow, qwMul, ih]
      exact hgen (2 * k + 1)
    dsimp [η]
    rw [qwPow_mul, hsgn_pow, qwPow_mul, hw_pow]
    nth_rw 1 [show 2 * k + 1 = (k + 1) + k by omega]; rw [qwPow_add Nq eps (k + 1) k]
    -- Rearrange to isolate `qwMul (eps^k) (lin^(2k+1))` and apply `hsym`
    have hstep1 :
        qwMul Nq (sgn, 0)
          (qwMul Nq (qwMul Nq (qwPow Nq eps (k + 1)) (qwPow Nq eps k))
            (qwMul Nq (qwPow Nq lin (2 * k + 1)) (qwPow Nq lin_inv (2 * k + 1)))) =
        qwMul Nq (sgn, 0)
          (qwMul Nq (qwPow Nq eps (k + 1))
            (qwMul Nq (qwMul Nq (qwPow Nq eps k) (qwPow Nq lin (2 * k + 1)))
              (qwPow Nq lin_inv (2 * k + 1)))) := by
      simp only [qwMul_assoc]
    rw [hstep1, hsym]
    have hstep2 :
        qwMul Nq (sgn, 0)
          (qwMul Nq (qwPow Nq eps (k + 1))
            (qwMul Nq (qwMul Nq (qwPow Nq (qwConj eps) k) (qwPow Nq (qwConj lin) (2 * k + 1)))
              (qwPow Nq lin_inv (2 * k + 1)))) =
        qwMul Nq (sgn, 0)
          (qwMul Nq (qwPow Nq eps (k + 1))
            (qwMul Nq (qwPow Nq (qwConj eps) k)
              (qwMul Nq (qwPow Nq (qwConj lin) (2 * k + 1)) (qwPow Nq lin_inv (2 * k + 1))))) := by
      simp only [qwMul_assoc]
    rw [hstep2, hlin_cancel]
    have hstep3 :
        qwMul Nq (sgn, 0)
          (qwMul Nq (qwPow Nq eps (k + 1)) (qwMul Nq (qwPow Nq (qwConj eps) k) (1, 0))) =
        qwMul Nq eps
          (qwMul Nq (sgn, 0) (qwMul Nq (qwPow Nq eps k) (qwPow Nq (qwConj eps) k))) := by
      rw [show k + 1 = 1 + k by omega, qwPow_add]
      have h1 : qwPow Nq eps 1 = eps := by ext <;> simp [qwPow, qwMul]
      rw [h1]
      ext <;> dsimp [qwMul] <;> ring
    rw [hstep3, heps_mul_conj]
    ext <;> dsimp [qwMul] <;> rw [hsgn2] <;> ring
  -- Step 4: Take trace to get `lucasPoly (2k+1)` evaluated at `t_q = 2 * η.1 ∈ ℚ` equals `2 * N`
  set tq : ℚ := 2 * η.1
  have htrace := qw_lucas_trace Nq η hη_norm (2 * k + 1)
  have hconj_pow : (qwPow Nq (qwConj η) (2 * k + 1)).1 = Nq := by
    rw [← qwConj_pow, hη_pow]; rfl
  have hη_pow1 : (qwPow Nq η (2 * k + 1)).1 = Nq := by rw [hη_pow]
  rw [hη_pow1, hconj_pow] at htrace
  have htrace_tq : Polynomial.aeval tq (lucasPoly (2 * k + 1)) = 2 * Nq := by
    change Nq + Nq = Polynomial.aeval tq (lucasPoly (2 * k + 1)) at htrace
    linarith
  have hroot : Polynomial.aeval tq (lucasPoly (2 * k + 1) - Polynomial.C (2 * N)) = 0 := by
    rw [map_sub, Polynomial.aeval_C, eq_intCast, htrace_tq]
    push_cast; dsimp [Nq]; ring
  -- Step 5: `lucasPoly (2k+1) - C (2*N)` is monic in `ℤ[X]`, so rational root `tq` is an integer `t : ℤ`
  have ⟨hmon_L, hdeg_L⟩ := lucasPoly_monic_deg (2 * k + 1) (by omega)
  have hmon : (lucasPoly (2 * k + 1) - Polynomial.C (2 * N)).Monic := by
    rw [sub_eq_add_neg, ← map_neg]
    exact hmon_L.add_of_left (by
      rw [Polynomial.degree_eq_natDegree hmon_L.ne_zero, hdeg_L]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (by omega : 0 < 2 * k + 1)))
  obtain ⟨t, ht_eq⟩ := isInteger_of_is_root_of_monic hmon hroot
  have htq_eq : tq = (t : ℚ) := by simpa [eq_intCast] using ht_eq.symm
  have hL_eq : lucasL t (2 * k + 1) = 2 * N := by
    rw [htq_eq] at htrace_tq
    have hev : Polynomial.aeval (t : ℚ) (lucasPoly (2 * k + 1)) = ((lucasL t (2 * k + 1) : ℤ) : ℚ) := by
      rw [← lucasPoly_eval_int t (2 * k + 1), Polynomial.aeval_def, Polynomial.eval]
      exact (Polynomial.hom_eval₂ (lucasPoly (2 * k + 1)) (RingHom.id ℤ) (Int.castRingHom ℚ) t).symm
    have hq : ((lucasL t (2 * k + 1) : ℤ) : ℚ) = ((2 * N : ℤ) : ℚ) := by
      rw [← hev, htrace_tq]; dsimp [Nq]; push_cast; ring
    exact Int.cast_injective hq
  -- Step 6: `t ≥ 1` (since `L_{2k+1}(t) = 2*N > 0` and `L_{2k+1}(-t) = -L_{2k+1}(t)`)
  have ht_pos : 1 ≤ t := by
    by_contra hle
    push Not at hle
    have hneg : ∀ m : ℕ, lucasL (-t) (2 * m + 1) = -lucasL t (2 * m + 1) := by
      intro m
      have hboth : ∀ n : ℕ, lucasL (-t) n = (-1) ^ n * lucasL t n := by
        intro n
        induction n using Nat.strong_induction_on with
        | h d ih =>
          match d with
          | 0 => simp [lucasL]
          | 1 => simp [lucasL]
          | j + 2 =>
            change (-t) * lucasL (-t) (j + 1) + lucasL (-t) j =
              (-1) ^ (j + 2) * (t * lucasL t (j + 1) + lucasL t j)
            rw [ih (j + 1) (by omega), ih j (by omega)]
            rw [pow_succ, pow_succ]
            ring
      rw [hboth (2 * m + 1), Odd.neg_one_pow ⟨m, rfl⟩]; ring
    rcases lt_or_eq_of_le (show t ≤ 0 by omega) with hlt | rfl
    · have hmt : 1 ≤ -t := by omega
      have hpos_m := (lucasL_growth (-t) hmt (2 * k + 1)).1
      have hneg_v := hneg k
      have hpow_pos : (0 : ℤ) < (-t) ^ (2 * k + 1) := pow_pos (by omega) _
      linarith
    · rcases (lucasL_even_odd_structure 0 k).2 with ⟨B, hB⟩
      simp only [zero_mul] at hB
      linarith
  -- Step 7: Apply `lucasL_odd_ne_benchmark`
  exact lucasL_odd_ne_benchmark k b hk hb t ht_pos (by rw [hL_eq]; dsimp [N]; ring)

/-! ### Real embeddings and the coordinate bound (all `k ≥ 1`) -/

private theorem zwPow_real_eval (N : ℤ) (x : ℤ × ℤ) :
    ∀ n : ℕ,
      let S : ℝ := Real.sqrt ((N : ℝ) ^ 2 + 1)
      ((zwPow N x n).1 : ℝ) + ((zwPow N x n).2 : ℝ) * S = ((x.1 : ℝ) + (x.2 : ℝ) * S) ^ n ∧
      ((zwPow N x n).1 : ℝ) - ((zwPow N x n).2 : ℝ) * S = ((x.1 : ℝ) - (x.2 : ℝ) * S) ^ n := by
  intro n
  dsimp only
  set S : ℝ := Real.sqrt ((N : ℝ) ^ 2 + 1)
  have hS2 : S ^ 2 = (N : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  induction n with
  | zero => simp [zwPow]
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨?_, ?_⟩
    · change ((x.1 * (zwPow N x m).1 + (N ^ 2 + 1) * x.2 * (zwPow N x m).2 : ℤ) : ℝ) +
          ((x.1 * (zwPow N x m).2 + x.2 * (zwPow N x m).1 : ℤ) : ℝ) * S =
          ((x.1 : ℝ) + (x.2 : ℝ) * S) ^ (m + 1)
      rw [pow_succ' ((x.1 : ℝ) + (x.2 : ℝ) * S), ← ih1]
      push_cast
      linear_combination (x.2 : ℝ) * ((zwPow N x m).2 : ℝ) * (-hS2)
    · change ((x.1 * (zwPow N x m).1 + (N ^ 2 + 1) * x.2 * (zwPow N x m).2 : ℤ) : ℝ) -
          ((x.1 * (zwPow N x m).2 + x.2 * (zwPow N x m).1 : ℤ) : ℝ) * S =
          ((x.1 : ℝ) - (x.2 : ℝ) * S) ^ (m + 1)
      rw [pow_succ' ((x.1 : ℝ) - (x.2 : ℝ) * S), ← ih2]
      push_cast
      linear_combination (x.2 : ℝ) * ((zwPow N x m).2 : ℝ) * (-hS2)

/-- Exact closed form for every member `G_{2k+1, k}` of the infinite Pell-unit tower (`k ≥ 0`). -/
theorem G_2k1_k_real_closed_form (k : ℕ) (N U V : ℤ) :
    let S : ℝ := Real.sqrt ((N : ℝ) ^ 2 + 1)
    let ε : ℝ := (N : ℝ) + S
    2 * S * (G_Dr (2 * k + 1) k N U V : ℝ) =
      ε ^ k * ((U : ℝ) + ε⁻¹ * (V : ℝ)) ^ (2 * k + 1) +
        (-1 : ℝ) ^ k * ε ^ (k + 1) * ((V : ℝ) - ε⁻¹ * (U : ℝ)) ^ (2 * k + 1) := by
  dsimp only
  set S : ℝ := Real.sqrt ((N : ℝ) ^ 2 + 1)
  set ε : ℝ := (N : ℝ) + S
  have hS2 : S ^ 2 = (N : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hε_pos : 0 < ε := by
    have hS_gt : |(N : ℝ)| < S := by
      have : |(N : ℝ)| ^ 2 < S ^ 2 := by rw [sq_abs, hS2]; linarith
      exact (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp this
    have := neg_abs_le (N : ℝ)
    dsimp [ε]; linarith
  have hε_inv : ε⁻¹ = S - (N : ℝ) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [ε]
    linear_combination hS2
  have h1 := zwPow_real_eval N (N, 1) k
  have h2 := zwPow_real_eval N (U - N * V, V) (2 * k + 1)
  set C : ℝ := ((zwPow N (N, 1) k).1 : ℝ)
  set D : ℝ := ((zwPow N (N, 1) k).2 : ℝ)
  set A : ℝ := ((zwPow N (U - N * V, V) (2 * k + 1)).1 : ℝ)
  set B : ℝ := ((zwPow N (U - N * V, V) (2 * k + 1)).2 : ℝ)
  have hplus : (C + D * S) * (A + B * S) = ε ^ k * ((U : ℝ) + ε⁻¹ * (V : ℝ)) ^ (2 * k + 1) := by
    rw [h1.1, h2.1]
    congr 1
    · dsimp [ε]; push_cast; ring
    · rw [hε_inv]; push_cast; ring
  have hminus : (C - D * S) * (A - B * S) =
      -((-1 : ℝ) ^ k * ε ^ (k + 1) * ((V : ℝ) - ε⁻¹ * (U : ℝ)) ^ (2 * k + 1)) := by
    rw [h1.2, h2.2]
    have hconj_e : (N : ℝ) - 1 * S = -ε⁻¹ := by rw [hε_inv]; ring
    have hconj_l : ((U - N * V : ℤ) : ℝ) - (V : ℝ) * S = -ε * ((V : ℝ) - ε⁻¹ * (U : ℝ)) := by
      have hmul : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε_pos.ne'
      push_cast
      calc (U : ℝ) - (N : ℝ) * (V : ℝ) - (V : ℝ) * S
          = (U : ℝ) - ((N : ℝ) + S) * (V : ℝ) := by ring
        _ = (U : ℝ) - ε * (V : ℝ) := rfl
        _ = (ε * ε⁻¹) * (U : ℝ) - ε * (V : ℝ) := by rw [hmul, one_mul]
        _ = -ε * ((V : ℝ) - ε⁻¹ * (U : ℝ)) := by ring
    dsimp only
    simp only [Int.cast_one]
    change ((N : ℝ) - (1 : ℝ) * S) ^ k * (((U - N * V : ℤ) : ℝ) - (V : ℝ) * S) ^ (2 * k + 1) =
      -((-1 : ℝ) ^ k * ε ^ (k + 1) * ((V : ℝ) - ε⁻¹ * (U : ℝ)) ^ (2 * k + 1))
    rw [hconj_e, hconj_l, neg_pow (ε⁻¹), mul_pow, neg_pow ε]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    rw [hodd]
    have hpow_cancel : (ε⁻¹) ^ k * ε ^ (2 * k + 1) = ε ^ (k + 1) := by
      rw [inv_pow, show 2 * k + 1 = k + (k + 1) by omega, pow_add, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k hε_pos.ne'), one_mul]
    calc (-1 : ℝ) ^ k * (ε⁻¹) ^ k * (-1 * ε ^ (2 * k + 1) * ((V : ℝ) - ε⁻¹ * (U : ℝ)) ^ (2 * k + 1))
        = -((-1 : ℝ) ^ k * ((ε⁻¹) ^ k * ε ^ (2 * k + 1)) * ((V : ℝ) - ε⁻¹ * (U : ℝ)) ^ (2 * k + 1)) := by ring
      _ = -((-1 : ℝ) ^ k * ε ^ (k + 1) * ((V : ℝ) - ε⁻¹ * (U : ℝ)) ^ (2 * k + 1)) := by rw [hpow_cancel]
  have hG : (G_Dr (2 * k + 1) k N U V : ℝ) = C * B + D * A := by
    unfold G_Dr zwMul; push_cast; rfl
  rw [hG]
  linarith

set_option maxHeartbeats 800000 in
/-- Universal quantitative tower bound for all `k ≥ 1`, `N ≥ 377`:
whenever `8 (2 N + 1)^(2k - 2) m^(2k + 1) ≤ g² p^(2k - 1)` and `g p^(2k) ≤ |G_{2k+1, k}|`,
we have `3^(2k + 1) g p^(2k) < (4 |V|)^(2k + 1) (2 N + 1)^k`. -/
theorem tower_coordinate_bound (k : ℕ) (hk : 1 ≤ k) (N p U V m g : ℤ)
    (hN : 377 ≤ N) (hp : 0 < p) (hm : 0 < m) (hg : 0 < g)
    (hnorm : U ^ 2 + V ^ 2 = m * p)
    (hlo : g * p ^ (2 * k) ≤ |G_Dr (2 * k + 1) k N U V|)
    (hshort : 8 * (2 * N + 1) ^ (2 * k - 2) * m ^ (2 * k + 1) ≤ g ^ 2 * p ^ (2 * k - 1)) :
    3 ^ (2 * k + 1) * (g : ℝ) * (p : ℝ) ^ (2 * k) <
      (4 * |(V : ℝ)|) ^ (2 * k + 1) * (2 * (N : ℝ) + 1) ^ k := by
  set Nr : ℝ := (N : ℝ)
  set pr : ℝ := (p : ℝ)
  set mr : ℝ := (m : ℝ)
  set gr : ℝ := (g : ℝ)
  set Ur : ℝ := (U : ℝ)
  set Vr : ℝ := (V : ℝ)
  have hNr : (377 : ℝ) ≤ Nr := by dsimp [Nr]; exact_mod_cast hN
  have hpr : 0 < pr := by dsimp [pr]; exact_mod_cast hp
  have hmr : 0 < mr := by dsimp [mr]; exact_mod_cast hm
  have hgr : 0 < gr := by dsimp [gr]; exact_mod_cast hg
  have hnorm_r : Ur ^ 2 + Vr ^ 2 = mr * pr := by dsimp [Ur, Vr, mr, pr]; exact_mod_cast hnorm
  set S : ℝ := Real.sqrt (Nr ^ 2 + 1)
  set ε : ℝ := Nr + S
  have hS2 : S ^ 2 = Nr ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hS_gt_N : Nr < S := by
    have : Nr ^ 2 < S ^ 2 := by rw [hS2]; linarith
    exact (sq_lt_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp this
  have hS_pos : 0 < S := by linarith
  have h2S_lt : 2 * S < 2 * Nr + 1 := by
    have : (2 * S) ^ 2 < (2 * Nr + 1) ^ 2 := by
      have : (2 * S) ^ 2 = 4 * S ^ 2 := by ring
      rw [this, hS2]; nlinarith
    exact (sq_lt_sq₀ (by positivity) (by linarith)).mp this
  have hε_gt : 2 * Nr < ε := by dsimp [ε]; linarith
  have hε_lt_2S : ε < 2 * S := by dsimp [ε]; linarith
  have hε_lt : ε < 2 * Nr + 1 := lt_trans hε_lt_2S h2S_lt
  have hε_pos : 0 < ε := by linarith
  have hε_inv : ε⁻¹ = S - Nr := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [ε]; linear_combination hS2
  have h1_inv2 : 1 + ε⁻¹ ^ 2 = 2 * S / ε := by
    field_simp [hε_pos.ne']
    dsimp [ε]; linear_combination -hS2
  -- Closed-form triangle inequality: `2 S * g p^(2k) ≤ |T1| + |T2|`
  set T1 : ℝ := ε ^ k * |Ur + ε⁻¹ * Vr| ^ (2 * k + 1)
  set T2 : ℝ := ε ^ (k + 1) * |Vr - ε⁻¹ * Ur| ^ (2 * k + 1)
  have hclosed := G_2k1_k_real_closed_form k N U V
  have hlo_r : 2 * S * (gr * pr ^ (2 * k)) ≤ T1 + T2 := by
    have hlo1 : gr * pr ^ (2 * k) ≤ |(G_Dr (2 * k + 1) k N U V : ℝ)| := by
      dsimp [gr, pr]; exact_mod_cast hlo
    have h1 : 2 * S * (gr * pr ^ (2 * k)) ≤ |2 * S * (G_Dr (2 * k + 1) k N U V : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * S)]
      exact mul_le_mul_of_nonneg_left hlo1 (by positivity)
    have h2 : |2 * S * (G_Dr (2 * k + 1) k N U V : ℝ)| ≤ T1 + T2 := by
      rw [hclosed]
      calc |ε ^ k * (Ur + ε⁻¹ * Vr) ^ (2 * k + 1) +
            (-1 : ℝ) ^ k * ε ^ (k + 1) * (Vr - ε⁻¹ * Ur) ^ (2 * k + 1)|
          ≤ |ε ^ k * (Ur + ε⁻¹ * Vr) ^ (2 * k + 1)| +
            |(-1 : ℝ) ^ k * ε ^ (k + 1) * (Vr - ε⁻¹ * Ur) ^ (2 * k + 1)| := abs_add_le _ _
        _ = T1 + T2 := by
            rw [abs_mul, abs_pow, abs_pow, abs_of_pos hε_pos,
              abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos hε_pos]
    linarith
  -- Bound `T1 ≤ S * g p^(2k)` using Cauchy–Schwarz `(U + ε⁻¹ V)^2 ≤ (m p) * (2 S / ε)`
  have hshort_r : 8 * (2 * Nr + 1) ^ (2 * k - 2) * mr ^ (2 * k + 1) ≤ gr ^ 2 * pr ^ (2 * k - 1) := by
    dsimp [Nr, mr, gr, pr]; exact_mod_cast hshort
  have hT1_le : T1 ≤ S * (gr * pr ^ (2 * k)) := by
    have hcs : (Ur + ε⁻¹ * Vr) ^ 2 ≤ mr * pr * (2 * S / ε) := by
      rw [← h1_inv2, ← hnorm_r]
      nlinarith [sq_nonneg (Ur * ε⁻¹ - Vr)]
    have hcs_abs : |Ur + ε⁻¹ * Vr| ^ 2 ≤ mr * pr * (2 * S / ε) := by
      rwa [sq_abs]
    have hT1_sq : T1 ^ 2 ≤ (S * (gr * pr ^ (2 * k))) ^ 2 := by
      have hpow_cs : (|Ur + ε⁻¹ * Vr| ^ 2) ^ (2 * k + 1) ≤ (mr * pr * (2 * S / ε)) ^ (2 * k + 1) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs_abs (2 * k + 1)
      have hT1_re : T1 ^ 2 = ε ^ (2 * k) * (|Ur + ε⁻¹ * Vr| ^ 2) ^ (2 * k + 1) := by
        dsimp [T1]; ring
      have hstep1 : T1 ^ 2 ≤ ε ^ (2 * k) * (mr * pr * (2 * S / ε)) ^ (2 * k + 1) := by
        rw [hT1_re]; exact mul_le_mul_of_nonneg_left hpow_cs (by positivity)
      have hsimp : ε ^ (2 * k) * (mr * pr * (2 * S / ε)) ^ (2 * k + 1) =
          (2 * S / ε) * (2 * S) ^ (2 * k - 2) * (4 * S ^ 2) * (mr * pr) ^ (2 * k + 1) := by
        set d : ℕ := 2 * k - 2
        have h2km2 : 2 * k + 1 = d + 3 := by omega
        have h2km2' : 2 * k = d + 2 := by omega
        rw [h2km2, h2km2', mul_pow, div_pow]
        field_simp [hε_pos.ne']
        ring
      have h2S_ratio : 2 * S / ε < 2 := by
        rw [div_lt_iff₀ hε_pos]; linarith
      have h2S_pow : (2 * S) ^ (2 * k - 2) ≤ (2 * Nr + 1) ^ (2 * k - 2) :=
        pow_le_pow_left₀ (by positivity) h2S_lt.le (2 * k - 2)
      have hmp_short : 8 * (2 * Nr + 1) ^ (2 * k - 2) * (mr * pr) ^ (2 * k + 1) ≤
          gr ^ 2 * pr ^ (4 * k) := by
        have h1 : (mr * pr) ^ (2 * k + 1) = mr ^ (2 * k + 1) * pr ^ (2 * k + 1) := mul_pow _ _ _
        have h2 : pr ^ (4 * k) = pr ^ (2 * k - 1) * pr ^ (2 * k + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, h2]
        have := mul_le_mul_of_nonneg_right hshort_r (pow_nonneg hpr.le (2 * k + 1))
        linarith
      calc T1 ^ 2 ≤ (2 * S / ε) * (2 * S) ^ (2 * k - 2) * (4 * S ^ 2) * (mr * pr) ^ (2 * k + 1) := by
            rwa [← hsimp]
        _ ≤ 2 * (2 * Nr + 1) ^ (2 * k - 2) * (4 * S ^ 2) * (mr * pr) ^ (2 * k + 1) := by
            have ha : 2 * S / ε * (2 * S) ^ (2 * k - 2) ≤ 2 * (2 * Nr + 1) ^ (2 * k - 2) :=
              mul_le_mul h2S_ratio.le h2S_pow (by positivity) (by norm_num)
            have hb : 0 ≤ (4 * S ^ 2) * (mr * pr) ^ (2 * k + 1) := by positivity
            nlinarith
        _ = S ^ 2 * (8 * (2 * Nr + 1) ^ (2 * k - 2) * (mr * pr) ^ (2 * k + 1)) := by ring
        _ ≤ S ^ 2 * (gr ^ 2 * pr ^ (4 * k)) := mul_le_mul_of_nonneg_left hmp_short (sq_nonneg S)
        _ = (S * (gr * pr ^ (2 * k))) ^ 2 := by ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hT1_sq
  -- Hence `T2 ≥ S * g p^(2k)`, and using `ε < 2 S` gives `2 * (2 N + 1)^k * (|V| + ε⁻¹ √(mp))^(2k+1) ≥ g p^(2k)`
  have hT2_ge : S * (gr * pr ^ (2 * k)) ≤ T2 := by linarith
  have hT2_ub : T2 ≤ 2 * S * (2 * Nr + 1) ^ k * (|Vr| + ε⁻¹ * Real.sqrt (mr * pr)) ^ (2 * k + 1) := by
    have hU_le : |Ur| ≤ Real.sqrt (mr * pr) := by
      have : |Ur| ^ 2 ≤ (Real.sqrt (mr * pr)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg Vr]
      exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp this
    have htri : |Vr - ε⁻¹ * Ur| ≤ |Vr| + ε⁻¹ * Real.sqrt (mr * pr) := by
      have h1 : |Vr - ε⁻¹ * Ur| ≤ |Vr| + |ε⁻¹ * Ur| := abs_sub Vr (ε⁻¹ * Ur)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε_pos)] at h1
      have h2 : ε⁻¹ * |Ur| ≤ ε⁻¹ * Real.sqrt (mr * pr) :=
        mul_le_mul_of_nonneg_left hU_le (inv_pos.mpr hε_pos).le
      linarith
    have hpow : |Vr - ε⁻¹ * Ur| ^ (2 * k + 1) ≤ (|Vr| + ε⁻¹ * Real.sqrt (mr * pr)) ^ (2 * k + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) htri (2 * k + 1)
    have hε_pow : ε ^ (k + 1) ≤ 2 * S * (2 * Nr + 1) ^ k := by
      rw [pow_succ']
      exact mul_le_mul hε_lt_2S.le (pow_le_pow_left₀ hε_pos.le hε_lt.le k) (by positivity) (by positivity)
    dsimp [T2]
    exact mul_le_mul hε_pow hpow (by positivity) (by positivity)
  have hsum_ge : gr * pr ^ (2 * k) ≤ 2 * (2 * Nr + 1) ^ k * (|Vr| + ε⁻¹ * Real.sqrt (mr * pr)) ^ (2 * k + 1) := by
    have h1 := le_trans hT2_ge hT2_ub
    have hre : 2 * S * (2 * Nr + 1) ^ k * (|Vr| + ε⁻¹ * Real.sqrt (mr * pr)) ^ (2 * k + 1) =
        S * (2 * (2 * Nr + 1) ^ k * (|Vr| + ε⁻¹ * Real.sqrt (mr * pr)) ^ (2 * k + 1)) := by ring
    rw [hre] at h1
    exact le_of_mul_le_mul_left h1 hS_pos
  -- Compare the two real embeddings under the negation of the claimed gap.
  by_contra hcon
  push Not at hcon
  set M : ℝ := (|Vr| + ε⁻¹ * Real.sqrt (mr * pr))
  have hM_pos : 0 < M := by
    have h1 : 0 < 2 * (2 * Nr + 1) ^ k * M ^ (2 * k + 1) := lt_of_lt_of_le (by positivity) hsum_ge
    by_contra hle0
    push Not at hle0
    have hM0 : M = 0 := le_antisymm hle0 (by positivity)
    rw [hM0, zero_pow (by omega), mul_zero] at h1
    exact lt_irrefl 0 h1
  -- The integer inequality 6859 > 6750 gives the factor 19/5 in odd degrees at least three.
  have hV_lt : 4 * |Vr| < (19 / 5 : ℝ) * M := by
    have hpow_le : (4 * |Vr|) ^ (2 * k + 1) * (2 * Nr + 1) ^ k ≤
        (3 ^ (2 * k + 1) * 2 * M ^ (2 * k + 1)) * (2 * Nr + 1) ^ k := by
      nlinarith [pow_pos (by linarith : 0 < 2 * Nr + 1) k, pow_pos (by norm_num : (0 : ℝ) < 3) (2 * k + 1)]
    have h1 : (4 * |Vr|) ^ (2 * k + 1) ≤ 2 * 3 ^ (2 * k + 1) * M ^ (2 * k + 1) := by
      have hpos_den : 0 < (2 * Nr + 1) ^ k := pow_pos (by linarith) k
      have := le_of_mul_le_mul_right hpow_le hpos_den
      linarith
    have hconst : (2 : ℝ) * 3 ^ (2 * k + 1) < (19 / 5 : ℝ) ^ (2 * k + 1) := by
      have hbase : (2 : ℝ) * 3 ^ 3 < (19 / 5 : ℝ) ^ 3 := by norm_num
      have htail : (3 : ℝ) ^ (2 * k - 2) ≤ (19 / 5 : ℝ) ^ (2 * k - 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * k - 2)
      have hre1 : (2 : ℝ) * 3 ^ (2 * k + 1) = (2 * 3 ^ 3) * 3 ^ (2 * k - 2) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      have hre2 : (19 / 5 : ℝ) ^ (2 * k + 1) = (19 / 5 : ℝ) ^ 3 * (19 / 5 : ℝ) ^ (2 * k - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hre1, hre2]
      have hs1 := mul_lt_mul_of_pos_right hbase (pow_pos (by norm_num : (0 : ℝ) < 3) (2 * k - 2))
      have hs2 := mul_le_mul_of_nonneg_left htail (pow_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 5) 3)
      linarith
    have hstrict : (4 * |Vr|) ^ (2 * k + 1) < ((19 / 5 : ℝ) * M) ^ (2 * k + 1) := by
      rw [mul_pow (19 / 5 : ℝ) M]
      have := mul_lt_mul_of_pos_right hconst (pow_pos hM_pos (2 * k + 1))
      linarith
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (by positivity) hge (2 * k + 1)
    linarith
  -- Bound the remaining contribution from the inverse unit.
  have herr_lt : 20 * (ε⁻¹ * Real.sqrt (mr * pr)) < M := by
    have hmp_short : 8 * (2 * Nr + 1) ^ (2 * k - 2) * (mr * pr) ^ (2 * k + 1) ≤ gr ^ 2 * pr ^ (4 * k) := by
      have h1 : (mr * pr) ^ (2 * k + 1) = mr ^ (2 * k + 1) * pr ^ (2 * k + 1) := mul_pow _ _ _
      have h2 : pr ^ (4 * k) = pr ^ (2 * k - 1) * pr ^ (2 * k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, h2]
      have := mul_le_mul_of_nonneg_right hshort_r (pow_nonneg hpr.le (2 * k + 1))
      linarith
    have hsq_bound : (20 * (ε⁻¹ * Real.sqrt (mr * pr))) ^ (4 * k + 2) < M ^ (4 * k + 2) := by
      have hreL : (20 * (ε⁻¹ * Real.sqrt (mr * pr))) ^ (4 * k + 2) =
          (20 : ℝ) ^ (4 * k + 2) * (ε⁻¹) ^ (4 * k + 2) * (mr * pr) ^ (2 * k + 1) := by
        rw [mul_pow, mul_pow, show 4 * k + 2 = 2 * (2 * k + 1) by ring,
          pow_mul (Real.sqrt (mr * pr)), Real.sq_sqrt (by positivity)]
        ring
      have hM_sq : gr ^ 2 * pr ^ (4 * k) ≤ 4 * (2 * Nr + 1) ^ (2 * k) * M ^ (4 * k + 2) := by
        have := mul_self_le_mul_self (by positivity) hsum_ge
        have hreR : (2 * (2 * Nr + 1) ^ k * M ^ (2 * k + 1)) * (2 * (2 * Nr + 1) ^ k * M ^ (2 * k + 1)) =
            4 * (2 * Nr + 1) ^ (2 * k) * M ^ (4 * k + 2) := by ring
        have hreL2 : (gr * pr ^ (2 * k)) * (gr * pr ^ (2 * k)) = gr ^ 2 * pr ^ (4 * k) := by ring
        linarith
      have h20 : (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 < 2 * ε ^ (4 * k + 2) := by
        have hε_big : (754 : ℝ) < ε := by linarith
        have h2N_le : 2 * Nr + 1 < (2 : ℝ) * ε := by linarith
        have h2N2 : (2 * Nr + 1) ^ 2 < 4 * ε ^ 2 := by nlinarith
        have hpow_20 : (20 : ℝ) ^ (4 * k + 2) * (4 * ε ^ 2) < 2 * ε ^ (4 * k + 2) := by
          have hε_gt_200 : (200 : ℝ) < ε := by linarith
          have h4k : (200 : ℝ) ^ (4 * k) < ε ^ (4 * k) :=
            pow_lt_pow_left₀ hε_gt_200 (by norm_num) (by omega)
          have h10 : (800 : ℝ) < (10 : ℝ) ^ (4 * k) := by
            have hge4 : 4 ≤ 4 * k := by omega
            have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hge4
            linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]
          have h800 : (800 : ℝ) * (20 : ℝ) ^ (4 * k) < (200 : ℝ) ^ (4 * k) := by
            rw [show (200 : ℝ) = 10 * 20 by norm_num, mul_pow]
            exact mul_lt_mul_of_pos_right h10 (by positivity)
          have hlt4k : (800 : ℝ) * (20 : ℝ) ^ (4 * k) < ε ^ (4 * k) := lt_trans h800 h4k
          have hmul := mul_lt_mul_of_pos_left hlt4k (by positivity : (0 : ℝ) < 2 * ε ^ 2)
          have hL : (2 * ε ^ 2) * (800 * (20 : ℝ) ^ (4 * k)) = (20 : ℝ) ^ (4 * k + 2) * (4 * ε ^ 2) := by ring
          have hR : (2 * ε ^ 2) * ε ^ (4 * k) = 2 * ε ^ (4 * k + 2) := by ring
          linarith
        have := mul_lt_mul_of_pos_left h2N2 (pow_pos (by norm_num : (0 : ℝ) < 20) (4 * k + 2))
        linarith
      have hkey : (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * (mr * pr) ^ (2 * k + 1) *
            (8 * (2 * Nr + 1) ^ (2 * k - 2)) ≤
          (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * (gr ^ 2 * pr ^ (4 * k)) := by
        have := mul_le_mul_of_nonneg_left hmp_short (by positivity : 0 ≤ (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2)
        linarith
      have hkey2 : 8 * (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ (2 * k) * (mr * pr) ^ (2 * k + 1) ≤
          4 * (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * (2 * Nr + 1) ^ (2 * k) * M ^ (4 * k + 2) := by
        have hreA : (2 * Nr + 1) ^ 2 * (2 * Nr + 1) ^ (2 * k - 2) = (2 * Nr + 1) ^ (2 * k) := by
          rw [← pow_add]; congr 1; omega
        have hA : (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * (mr * pr) ^ (2 * k + 1) *
            (8 * (2 * Nr + 1) ^ (2 * k - 2)) =
            8 * (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ (2 * k) * (mr * pr) ^ (2 * k + 1) := by
          calc _ = 8 * (20 : ℝ) ^ (4 * k + 2) * ((2 * Nr + 1) ^ 2 * (2 * Nr + 1) ^ (2 * k - 2)) *
                (mr * pr) ^ (2 * k + 1) := by ring
            _ = _ := by rw [hreA]
        have hB := mul_le_mul_of_nonneg_left hM_sq (by positivity : 0 ≤ (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2)
        linarith
      have hcancel : 2 * (20 : ℝ) ^ (4 * k + 2) * (mr * pr) ^ (2 * k + 1) ≤
          (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * M ^ (4 * k + 2) := by
        have hpos_d : 0 < 4 * (2 * Nr + 1) ^ (2 * k) := by positivity
        have hre1 : 8 * (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ (2 * k) * (mr * pr) ^ (2 * k + 1) =
            (2 * (20 : ℝ) ^ (4 * k + 2) * (mr * pr) ^ (2 * k + 1)) * (4 * (2 * Nr + 1) ^ (2 * k)) := by ring
        have hre2 : 4 * (20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * (2 * Nr + 1) ^ (2 * k) * M ^ (4 * k + 2) =
            ((20 : ℝ) ^ (4 * k + 2) * (2 * Nr + 1) ^ 2 * M ^ (4 * k + 2)) * (4 * (2 * Nr + 1) ^ (2 * k)) := by ring
        rw [hre1, hre2] at hkey2
        exact le_of_mul_le_mul_right hkey2 hpos_d
      have hlt_fin : 2 * (20 : ℝ) ^ (4 * k + 2) * (mr * pr) ^ (2 * k + 1) <
          2 * ε ^ (4 * k + 2) * M ^ (4 * k + 2) := by
        have := mul_lt_mul_of_pos_right h20 (pow_pos hM_pos (4 * k + 2))
        linarith
      rw [hreL, inv_pow]
      have hpos_e : 0 < 2 * ε ^ (4 * k + 2) := by positivity
      have hmul_e : (20 : ℝ) ^ (4 * k + 2) * (ε ^ (4 * k + 2))⁻¹ * (mr * pr) ^ (2 * k + 1) *
            (2 * ε ^ (4 * k + 2)) =
          2 * (20 : ℝ) ^ (4 * k + 2) * (mr * pr) ^ (2 * k + 1) := by
        field_simp [hε_pos.ne']
      have hmul_r : M ^ (4 * k + 2) * (2 * ε ^ (4 * k + 2)) =
          2 * ε ^ (4 * k + 2) * M ^ (4 * k + 2) := by ring
      nlinarith
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ hM_pos.le hge (4 * k + 2)
    linarith
  -- Contradiction: `4 * M = 4 * |Vr| + 4 * (ε⁻¹ * √(mp)) < (19/5) M + (4/20) M = 4 * M`
  have hM_def : M = |Vr| + ε⁻¹ * Real.sqrt (mr * pr) := rfl
  linarith

/-- Raising the degree by four multiplies by the square of
`(N+ω)(U-NV+Vω)² = P+Lω`, where `P=N(U²-V²)+2UV` and `L=U²+V²`. -/
private theorem mixed_step (k : ℕ) {N U V g : ℤ} (hgN : g ∣ 2*N)
    (hgUV : g ∣ U*V) (hold : g ∣ G_Dr (2*k+1) k N U V) :
    g ∣ G_Dr (2*(k+2)+1) (k+2) N U V := by
  let P := N*(U^2-V^2)+2*U*V
  let L := U^2+V^2
  have hp : g ∣ 2*P := by
    have e : 2*P = (2*N)*(U^2-V^2)+4*(U*V) := by dsimp [P]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left hgN _) (dvd_mul_of_dvd_right hgUV _)
  have he : G_Dr (2*(k+2)+1) (k+2) N U V =
      (P^2+(N^2+1)*L^2)*G_Dr (2*k+1) k N U V +
      (2*P*L)*H_Dr (2*k+1) k N U V := by
    rw [show 2*(k+2)+1 = (2*k+1)+4 by omega]
    simp only [G_Dr,H_Dr,zwPow,zwMul,P,L]
    ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hold _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _)

/-- An even index admits any common divisor of `V` and `2N`, and an odd index
admits any common divisor of `U` and `2N`. -/
theorem odd_form_mixed_dvd (k : ℕ) {N U V g : ℤ} (hgN : g ∣ 2*N)
    (hcoord : (Even k ∧ g ∣ V) ∨ (Odd k ∧ g ∣ U)) :
    g ∣ G_Dr (2*k+1) k N U V := by
  rcases hcoord with ⟨⟨t, ht⟩, hv⟩ | ⟨⟨t, ht⟩, hu⟩
  · have aux : ∀ t : ℕ, g ∣ G_Dr (2*(2*t)+1) (2*t) N U V := by
      intro i
      induction i with
      | zero => simpa [G_Dr,zwPow,zwMul] using hv
      | succ i ih =>
        rw [show 2*(i+1) = 2*i+2 by omega]
        exact mixed_step (2*i) hgN (dvd_mul_of_dvd_right hv _) ih
    simpa only [show k = 2*t by omega] using aux t
  · have aux : ∀ t : ℕ, g ∣ G_Dr (2*(2*t+1)+1) (2*t+1) N U V := by
      intro i
      induction i with
      | zero =>
        change g ∣ G_Dr 3 1 N U V
        rw [G_3_1_eq_F3]
        have e : F3 N U V = U*(U^2+3*V^2)-(2*N)*V^3 := by unfold F3; ring
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hgN _)
      | succ i ih =>
        rw [show 2*(i+1)+1 = (2*i+1)+2 by omega]
        exact mixed_step (2*i+1) hgN (dvd_mul_of_dvd_left hu _) ih
    simpa only [ht] using aux t

/-- The nonvanishing and mixed-divisibility theorems supply the lower bound
required by the real estimate on the fixed-coefficient Gaussian lattice. -/
theorem odd_form_coordinate_gap (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    {N p U V m g : ℤ} (hN : N = 13*29^b) (hp : 0 < p) (hm : 0 < m)
    (hg : 0 < g) (hrow : p^2 ∣ N^2+1) (hlat : p ∣ U-N*V)
    (hnorm : U^2+V^2=m*p) (hgN : g ∣ 2*N) (hcop : IsCoprime g p)
    (hcoord : (Even k ∧ g ∣ V) ∨ (Odd k ∧ g ∣ U))
    (hshort : 8*(2*N+1)^(2*k-2)*m^(2*k+1) ≤ g^2*p^(2*k-1)) :
    3^(2*k+1)*(g : ℝ)*(p : ℝ)^(2*k) <
      (4*|(V : ℝ)|)^(2*k+1)*(2*(N : ℝ)+1)^k := by
  have hn377 : 377 ≤ N := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 29) hb
    rw [hN]
    nlinarith only [hpow]
  have hNZ : U ≠ 0 ∨ V ≠ 0 := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have hpos := mul_pos hm hp
    simp at hnorm
    omega
  have hnon : G_Dr (2*k+1) k N U V ≠ 0 := by
    rw [hN]
    exact G_2k1_k_ne_zero k b hk hb U V hNZ
  have hpDiv : p^(2*k) ∣ G_Dr (2*k+1) k N U V := by
    simpa using G_Dr_dvd (2*k+1) k (by omega) N p U V hrow hlat
  have hdiv := (hcop.pow_right : IsCoprime g (p^(2*k))).mul_dvd
    (odd_form_mixed_dvd k hgN hcoord) hpDiv
  have hbound := Int.le_of_dvd (abs_pos.mpr hnon) ((dvd_abs _ _).mpr hdiv)
  exact tower_coordinate_bound k hk N p U V m g hn377 hp hm hg hnorm hbound hshort

end GaussianPellTower

#print axioms GaussianPellTower.G_Dr_dvd
#print axioms GaussianPellTower.H_Dr_dvd
#print axioms GaussianPellTower.G_3_1_eq_F3
#print axioms GaussianPellTower.G_4_1_eq_F4
#print axioms GaussianPellTower.G_5_2_eq_F5
#print axioms GaussianPellTower.G_7_3_eq_F7
#print axioms GaussianPellTower.quartic_sum_of_squares
#print axioms GaussianPellTower.quartic_exact_gap
#print axioms GaussianPellTower.quartic_coordinate_gap
#print axioms GaussianPellTower.quartic_gaussian_direction
#print axioms GaussianPellTower.quartic_sharp_control
#print axioms GaussianPellTower.F5_discriminant
#print axioms GaussianPellTower.F5_ne_zero
#print axioms GaussianPellTower.F5_coordinate_gap
#print axioms GaussianPellTower.F5_gaussian_direction
#print axioms GaussianPellTower.F5_zero_branch_control
#print axioms GaussianPellTower.lucasL_comp_odd
#print axioms GaussianPellTower.lucasL_odd_ne_benchmark
#print axioms GaussianPellTower.G_2k1_k_ne_zero
#print axioms GaussianPellTower.G_2k1_k_real_closed_form
#print axioms GaussianPellTower.tower_coordinate_bound

#print axioms GaussianPellTower.odd_form_mixed_dvd
#print axioms GaussianPellTower.odd_form_coordinate_gap
