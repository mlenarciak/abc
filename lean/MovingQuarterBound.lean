import MovingPrimeQuarter
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.RingTheory.Int.Basic

namespace MovingPrimeQuarter

private theorem auxiliary_size (z m p : ℤ) (hz : |z| = p) (hm : 1 ≤ m) (hmp : m ≤ p) :
    |auxiliaryPolynomial z m| ≤ 763 * (m ^ 2 * p) + 7 * p ^ 2 := by
  have hp : 1 ≤ p := hm.trans hmp
  have h₁ : m ≤ m ^ 2 := by nlinarith [mul_nonneg (by omega : 0 ≤ m - 1) (by omega : 0 ≤ m)]
  have h₂ : m ^ 2 ≤ m ^ 2 * p := by nlinarith [mul_nonneg (sq_nonneg m) (by omega : 0 ≤ p - 1)]
  have h₃ : p ≤ m ^ 2 * p := by nlinarith [mul_nonneg (by omega : 0 ≤ m ^ 2 - 1) (by omega : 0 ≤ p)]
  have h₄ : m * p ≤ m ^ 2 * p := mul_le_mul_of_nonneg_right h₁ (by omega)
  have h₅ : m ^ 3 ≤ m ^ 2 * p := by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hmp)]
  calc
    |auxiliaryPolynomial z m| ≤ m ^ 3 + 112 * m ^ 2 * p + 28 * m ^ 2 + 224 * m * p +
        210 * m + 7 * p ^ 2 + 48 * p + 140 := by
      unfold auxiliaryPolynomial
      simp only [sub_eq_add_neg]
      repeat grw [abs_add_le]
      simp [abs_mul, abs_pow, hz, abs_of_nonneg (show 0 ≤ m by omega)]
    _ ≤ _ := by linarith

private theorem large_prime_bounds (x p m : ℤ) (hx : 170 ^ 4 < x) (hp : 0 < p) (hm : 0 < m)
    (hrow : p ^ 2 * m ≤ 170 * x ^ 2) (hlarge : x ^ 3 ≤ p ^ 4) :
    m ≤ p ∧ (m ^ 2 * p) ^ 4 ≤ 170 ^ 8 * x ^ 7 := by
  have hx₀ : 0 < x := by linarith
  have h₁ : x ^ 9 ≤ p ^ 12 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ x ^ 3) hlarge 3
  constructor
  · by_contra!
    have h₃ : p ^ 3 ≤ 170 * x ^ 2 := by
      calc
        p ^ 3 = p ^ 2 * p := by ring
        _ ≤ p ^ 2 * m := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg p)
        _ ≤ _ := hrow
    have hu := pow_le_pow_left₀ (by positivity : 0 ≤ p ^ 3) h₃ 4
    nlinarith only [hu, h₁, mul_pos (sub_pos.mpr hx) (show 0 < x ^ 8 by positivity)]
  · apply le_of_mul_le_mul_right (a := p ^ 12) _ (by positivity)
    calc
      (m ^ 2 * p) ^ 4 * p ^ 12 = (p ^ 2 * m) ^ 8 := by ring
      _ ≤ (170 * x ^ 2) ^ 8 := pow_le_pow_left₀ (by positivity) hrow _
      _ = (170 ^ 8 * x ^ 7) * x ^ 9 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

/-- The seventh-power contact excludes a divisor with t⁴ = 29⁵x. -/
theorem excludes_quarter_divisor (x t z m : ℤ) (hx : 170 ^ 4 < x) (ht : 0 < t)
    (hscale : t ^ 4 = 29 ^ 5 * x) (hdiv : t ^ 7 ∣ x ^ 2)
    (hrow : z ^ 2 * m = 169 * x ^ 2 + 1) (hlarge : x ^ 3 ≤ z ^ 4)
    (hz : Odd z) (hmEven : Even m) : ¬ t ∣ z - 1 := by
  intro hc
  let p := |z|
  have hx₀ : 0 < x := by linarith
  have hz₀ : z ≠ 0 := by obtain ⟨k,hk⟩ := hz; omega
  have hp : 0 < p := abs_pos.mpr hz₀
  have hp₂ : p ^ 2 = z ^ 2 := sq_abs z
  have hp₄ : p ^ 4 = z ^ 4 := by calc
    p ^ 4 = (p ^ 2) ^ 2 := by ring
    _ = z ^ 4 := by rw [hp₂]; ring
  have hm : 0 < m := by
    by_contra!
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) this]
  have hrow' : p ^ 2 * m ≤ 170 * x ^ 2 := by rw [hp₂,hrow]; nlinarith
  obtain ⟨hmp, hpow⟩ := large_prime_bounds x p m hx hp hm hrow' (hp₄ ▸ hlarge)
  have hrowdiv : t ^ 7 ∣ z ^ 2 * m - 1 := by
    rw [hrow, add_sub_cancel_right]
    exact dvd_mul_of_dvd_right hdiv _
  have htrow : t ∣ z ^ 2 * m - 1 := (dvd_pow_self t (by decide : 7 ≠ 0)).trans hrowdiv
  have htm : t ∣ m - 1 := by
    have hprod := dvd_mul_of_dvd_left hc ((z + 1) * m)
    rw [show m - 1 = (z ^ 2 * m - 1) - (z - 1) * ((z + 1) * m) by ring]
    exact dvd_sub htrow hprod
  have hm₂ : 1 < m := by obtain ⟨k,hk⟩ := hmEven; omega
  have htm' : t ≤ m := (Int.le_of_dvd (by omega : 0 < m - 1) htm).trans (by omega)
  have hX : (t ^ 7) ^ 4 = 29 ^ 35 * x ^ 7 := by
    calc
      (t ^ 7) ^ 4 = (t ^ 4) ^ 7 := by ring
      _ = _ := by rw [hscale]; ring
  have hfirst : 1526 * (m ^ 2 * p) < t ^ 7 := by
    by_contra!
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 7) this 4
    rw [hX, mul_pow] at h
    nlinarith only [h, hpow, show 0 < x ^ 7 by positivity]
  have hsecond : 14 * p ^ 2 < t ^ 7 := by
    apply lt_of_mul_lt_mul_right (a := t) _ ht.le
    have h := (mul_le_mul_of_nonneg_left htm' (sq_nonneg p)).trans hrow'
    have hX₂ : t ^ 7 * t = 29 ^ 10 * x ^ 2 := by
      calc
        t ^ 7 * t = (t ^ 4) ^ 2 := by ring
        _ = _ := by rw [hscale]; ring
    rw [hX₂]
    nlinarith only [h, show 0 < x ^ 2 by positivity]
  have hsize := auxiliary_size z m p rfl (by omega) hmp
  have hnon : auxiliaryPolynomial z m ≠ 0 := by
    obtain ⟨k,hk⟩ := auxiliary_odd z m hz hmEven
    omega
  have hd := seventh_power_dvd_auxiliary t z m hc hrowdiv
  have hda : t ^ 7 ∣ |auxiliaryPolynomial z m| := by
    rcases le_or_gt 0 (auxiliaryPolynomial z m) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg h, Int.dvd_neg]
  have hlo := Int.le_of_dvd (abs_pos.mpr hnon) hda
  linarith

private theorem row_parity (x z m : ℤ) (hx : Odd x) (hrow : z ^ 2 * m = 169 * x ^ 2 + 1) :
    Odd z ∧ Even m := by
  obtain ⟨a, ha⟩ := hx
  have hz : Odd z := by
    by_contra hn
    obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp hn
    have h : 4 * (k ^ 2 * m - 169 * a ^ 2 - 169 * a - 42) = 2 := by
      rw [hk, ha] at hrow
      linear_combination hrow
    omega
  refine ⟨hz, ?_⟩
  obtain ⟨k,hk⟩ := hz
  have h : m = 2 * (338 * a ^ 2 + 338 * a + 85 - 2 * k ^ 2 * m - 2 * k * m) := by
    rw [hk, ha] at hrow
    linear_combination hrow
  exact ⟨_, by simpa [two_mul] using h⟩

/-- On the benchmark progression the 29-adic depth of either signed prime is at most (b+1)/4.
The statement applies to every divisor 29ᵛ of z − 1 and every integral row. -/
theorem signed_quarter_cutoff (j v : ℕ) (z m : ℤ)
    (hrow : z ^ 2 * m = 169 * ((29 : ℤ) ^ (227 + 256 * j)) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ (227 + 256 * j)) ^ 3 ≤ z ^ 4)
    (hdepth : (29 : ℤ) ^ v ∣ z - 1) : 4 * v ≤ (227 + 256 * j) + 1 := by
  let b := 227 + 256 * j
  let e := 58 + 64 * j
  let x := (29 : ℤ) ^ b
  let t := (29 : ℤ) ^ e
  have hx : 170 ^ 4 < x := by
    have h := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 29) (show 7 ≤ b by dsimp [b]; omega)
    exact lt_of_lt_of_le (by decide : 170 ^ 4 < (29 : ℤ) ^ 7) h
  have hscale : t ^ 4 = 29 ^ 5 * x := by
    change ((29 : ℤ) ^ e) ^ 4 = 29 ^ 5 * 29 ^ b
    rw [← pow_mul, ← pow_add]
    congr 1
    dsimp [b,e]
    omega
  have hdiv : t ^ 7 ∣ x ^ 2 := by
    dsimp [t,x]
    rw [← pow_mul, ← pow_mul]
    apply pow_dvd_pow
    dsimp [b,e]
    omega
  have hxodd : Odd x := (show Odd (29 : ℤ) from ⟨14, by decide⟩).pow
  obtain ⟨hz,hm⟩ := row_parity x z m hxodd hrow
  have hnot := excludes_quarter_divisor x t z m hx (by dsimp [t]; positivity)
    hscale hdiv hrow hlarge hz hm
  by_contra!
  have hev : e ≤ v := by dsimp [e]; omega
  exact hnot ((pow_dvd_pow (29 : ℤ) hev).trans hdepth)

/-- The benchmark square-divisibility hypothesis yields the cutoff for either choice of sign. -/
theorem moving_prime_quarter_cutoff (j v : ℕ) (p σ : ℤ) (hs : σ = 1 ∨ σ = -1)
    (hsquare : p ^ 2 ∣ 169 * ((29 : ℤ) ^ (227 + 256 * j)) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ (227 + 256 * j)) ^ 3 ≤ p ^ 4)
    (hdepth : (29 : ℤ) ^ v ∣ p - σ) : 4 * v ≤ (227 + 256 * j) + 1 := by
  obtain ⟨m, hm⟩ := hsquare
  rcases hs with rfl | rfl
  · exact signed_quarter_cutoff j v p m hm.symm hlarge hdepth
  · apply signed_quarter_cutoff j v (-p) m
    · simpa only [neg_sq] using hm.symm
    · simpa only [Even.neg_pow (by decide : Even 4)] using hlarge
    · rw [show -p - 1 = -(p - -1) by ring, Int.dvd_neg]
      exact hdepth

/-- All factors of 29 in Y² − 1 lie in one of the two neighboring integers. -/
theorem signed_divisor_of_square_sub_one (Y : ℤ) (e : ℕ)
    (h : (29 : ℤ) ^ e ∣ Y ^ 2 - 1) :
    (29 : ℤ) ^ e ∣ Y - 1 ∨ (29 : ℤ) ^ e ∣ Y + 1 := by
  have hp : Prime (29 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rw [show Y ^ 2 - 1 = (Y - 1) * (Y + 1) by ring] at h
  by_cases hm : (29 : ℤ) ∣ Y - 1
  · have hn : ¬ (29 : ℤ) ∣ Y + 1 := by omega
    exact Or.inl (hp.pow_dvd_of_dvd_mul_right e hn h)
  · exact Or.inr (hp.pow_dvd_of_dvd_mul_left e hm h)

/-- A large square factor bounds the 29-adic depth of D − 1 on the benchmark progression. -/
theorem squarefree_kernel_quarter_cutoff (j v : ℕ) (D Y : ℤ)
    (hrow : D * Y ^ 2 = 169 * ((29 : ℤ) ^ (227 + 256 * j)) ^ 2 + 1)
    (hlarge : ((29 : ℤ) ^ (227 + 256 * j)) ^ 3 ≤ Y ^ 4)
    (hdepth : (29 : ℤ) ^ v ∣ D - 1) : 4 * v ≤ (227 + 256 * j) + 1 := by
  let b := 227 + 256 * j
  let e := 58 + 64 * j
  let x := (29 : ℤ) ^ b
  let t := (29 : ℤ) ^ e
  by_contra!
  have hev : e ≤ v := by dsimp [e]; omega
  have hD : t ∣ D - 1 := (pow_dvd_pow (29 : ℤ) hev).trans hdepth
  have hx : t ∣ x ^ 2 := by
    change (29 : ℤ) ^ e ∣ (29 ^ b) ^ 2
    rw [← pow_mul]
    apply pow_dvd_pow
    dsimp [e,b]
    omega
  have hY : t ∣ Y ^ 2 - 1 := by
    have hdiff : Y ^ 2 - 1 = 169 * x ^ 2 - (D - 1) * Y ^ 2 := by
      change D * Y ^ 2 = 169 * x ^ 2 + 1 at hrow
      linear_combination hrow
    rw [hdiff]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hD _)
  have hsquare : Y ^ 2 ∣ 169 * x ^ 2 + 1 := ⟨D, by rw [← hrow]; ring⟩
  have hcut : 4 * e ≤ b + 1 := by
    rcases signed_divisor_of_square_sub_one Y e hY with hm | hp
    · exact moving_prime_quarter_cutoff j e Y 1 (Or.inl rfl) hsquare hlarge hm
    · exact moving_prime_quarter_cutoff j e Y (-1) (Or.inr rfl) hsquare hlarge (by simpa using hp)
  dsimp [b,e] at hcut
  omega

end MovingPrimeQuarter

#print axioms MovingPrimeQuarter.excludes_quarter_divisor
#print axioms MovingPrimeQuarter.signed_quarter_cutoff

#print axioms MovingPrimeQuarter.moving_prime_quarter_cutoff

#print axioms MovingPrimeQuarter.signed_divisor_of_square_sub_one
#print axioms MovingPrimeQuarter.squarefree_kernel_quarter_cutoff
