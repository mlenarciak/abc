import ShiftOptimal

/-! A direct sum of powers charges only the radical of the two bases.
The square divisor and the cofactor can vary simultaneously. -/

namespace ABCHeight.Shift

open Real TwoNorms.Benchmark Digits UniqueFactorizationMonoid

private theorem power_charge {r s n c d y : ℕ} (hn : 0 < n) (hc : 0 < c)
    (eq : c = d*y^2) :
    radical (r^n * s^n * c)^2 ≤ radical (r*s)^2 * c * d := by
  have hr : radical (r^n * s^n * c) ≤ radical (r*s) * (y*d) := by
    refine (Nat.le_of_dvd (by positivity) radical_mul_dvd).trans ?_
    rw [← mul_pow, radical_pow _ hn.ne']
    exact Nat.mul_le_mul_left _
      (TriangleKernel.radical_of_repr hc (by rw [eq, mul_comm]))
  refine (Nat.pow_le_pow_left hr 2).trans_eq ?_
  rw [eq]
  ring

theorem power_kernel {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 8/3 ≤ η*(t+1.7396))
    {r s n c d y : ℕ} (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (cop : r.Coprime s)
    (hc : r^n+s^n=c) (eq : c = d*y^2) (hH : cost (master t) ≤ log c) :
    (1-2*η)*log c < 2*log (radical (r*s):ℕ) + log d := by
  have hc₀ : 0 < c := by rw [← hc]; positivity
  have hd : 0 < d := by
    by_contra! h
    rw [eq, Nat.eq_zero_of_le_zero h, zero_mul] at hc₀
    omega
  have hR := main ht hη h (pow_pos hr n) (pow_pos hs n) hc
    ((cop.pow_left n).pow_right n) hH
  have hr₀ : 0 < ((radical (r^n * s^n * c) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
  have hr₁ : 0 < ((radical (r*s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
  have hd₀ := log_le_log (by positivity)
    (show ((radical (r^n * s^n * c) : ℕ) : ℝ)^2 ≤ ((radical (r*s):ℕ):ℝ)^2 * c * d by
      exact_mod_cast power_charge hn hc₀ eq)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hd₀
  rw [Nat.radical_eq_prod_primeFactors] at hd₀
  unfold OAI.NumberTheory.ABC.radical at hR
  simp only [id_eq] at hR
  linarith only [hR,hd₀]

theorem square_divisor {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 8/3 ≤ η*(t+1.7396))
    {r s n c y : ℕ} (hr : 0 < r) (hs : 0 < s) (hn : 0 < n) (cop : r.Coprime s)
    (hc : r^n+s^n=c) (hy : y^2 ∣ c) (hH : cost (master t) ≤ log c) :
    (y:ℝ) < (radical (r*s) : ℕ) * (c:ℝ)^η := by
  obtain ⟨d,hd⟩ := hy
  rw [mul_comm] at hd
  have h₁ := power_kernel ht hη h hr hs hn cop hc hd hH
  have hc₀ : 0 < c := by rw [← hc]; positivity
  have hy₀ : 0 < y := by
    by_contra! h
    rw [hd,Nat.eq_zero_of_le_zero h] at hc₀
    simp at hc₀
  have hd₀ : 0 < d := by
    by_contra! h
    rw [hd,Nat.eq_zero_of_le_zero h,zero_mul] at hc₀
    omega
  have hr₁ : 0 < ((radical (r*s) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul hr₁.ne'
    (by positivity), Real.log_rpow (by positivity)]
  have he : log c = log d + 2*log y := by
    rw [hd,Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Nat.cast_ofNat]
  linarith only [h₁,he]

theorem univariate_266 {r d y : ℕ} (hr : 0 < r) (eq : r^4 + 1 = d*y^2)
    (hH : (tower 266:ℝ) ≤ 4 * log r) : (r:ℝ)^(15/8:ℝ) < d := by
  have h₀ : 4*log r ≤ log (r^4+1 : ℕ) := by
    have hh := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr
      (Nat.le_add_right (r^4) 1))
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
    exact hh
  have hh := power_kernel (by norm_num : (23:ℝ) ≤ 168.93)
    (by norm_num : (0:ℝ) < 1/64) (by norm_num) hr (by decide : 0 < 1)
    (by decide : 0 < 4) (Nat.coprime_one_right _) (by simp : r^4 + 1^4 = r^4 + 1) eq
    (cost_266.trans (hH.trans h₀))
  rw [mul_one] at hh
  have hr₁ : 0 < ((radical r:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
  have h₂ := log_le_log hr₁ (Nat.cast_le.mpr (Nat.radical_le_self_iff.mpr hr.ne'))
  have hd : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at eq
    omega
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow (by positivity)]
  linarith only [hh,h₀,h₂]

#print axioms power_kernel
#print axioms square_divisor
#print axioms univariate_266

end ABCHeight.Shift
