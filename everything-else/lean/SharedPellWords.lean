import Mathlib

namespace SharedPellWords

/-- Integral numerator of the norm of the difference of two reduced states. -/
theorem difference_norm {A : Type*} [CommRing A] (m P Q S T qPrev tPrev : A)
    (hp : P^2 + Q*qPrev = m) (hs : S^2 + T*tPrev = m) :
    (P*T-S*Q)^2 - m*(T-Q)^2 = Q*T*(2*m-2*P*S-T*qPrev-Q*tPrev) := by
  linear_combination T^2*hp + Q^2*hs

/-- Multiply forward and backward cylinder bounds by the exact norm. -/
theorem two_cylinder_bound {F B u v H : ℝ} (i : ℤ)
    (hH : 0 < H) (hB : 0 ≤ B) (hv : 0 ≤ v)
    (hFwd : F*u < 1) (hBack : B*v < 1) (hnorm : H*u*v = |(i : ℝ)|) :
    F*B*|(i : ℝ)| < H := by
  have hprod : (F*u)*(B*v) < 1 := calc
    (F*u)*(B*v) ≤ 1*(B*v) := mul_le_mul_of_nonneg_right hFwd.le (mul_nonneg hB hv)
    _ < 1 := by simpa using hBack
  calc
    F*B*|(i : ℝ)| = (F*u)*(B*v)*H := by rw [← hnorm]; ring
    _ < 1*H := mul_lt_mul_of_pos_right hprod hH
    _ = H := one_mul _

/-- A common word with continuant k is shorter in continuant than r+t,
where r is the square root of the radicand and t its integer part. -/
theorem continuant_lt {k c B H r t : ℝ} (i : ℤ) (hi : i ≠ 0)
    (hk : 0 ≤ k) (hc : 0 ≤ c) (hB : 1 ≤ B) (hrt : 0 ≤ r+t)
    (hpair : k*(k+c)*B*|(i : ℝ)| < H) (hH : H ≤ (r+t)^2) :
    k < r+t := by
  have hiR : 1 ≤ |(i : ℝ)| := by
    have h : (1 : ℤ) ≤ |i| := by
      have := abs_pos.mpr hi
      omega
    exact_mod_cast h
  have hkc : 0 ≤ k*(k+c) := mul_nonneg hk (add_nonneg hk hc)
  have h₁ : k*k ≤ k*(k+c) := mul_le_mul_of_nonneg_left (by linarith) hk
  have h₂ : k*(k+c) ≤ k*(k+c)*B := le_mul_of_one_le_right hkc hB
  have h₃ : k*(k+c)*B ≤ k*(k+c)*B*|(i : ℝ)| :=
    le_mul_of_one_le_right (mul_nonneg hkc (by linarith)) hiR
  have hsq : k*k < (r+t)^2 := lt_of_le_of_lt (h₁.trans (h₂.trans h₃)) (hpair.trans_le hH)
  nlinarith [sq_nonneg (k-(r+t))]

end SharedPellWords
