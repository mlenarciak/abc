import Mathlib.Tactic

/-! Integer transfer for an integral Taylor certificate on a smooth trace
fiber. The arithmetic lists of coefficients are checked by benchmark_trace_axis.py. -/

namespace TraceAxisCertificate

/-- Clear a unit multiple in the implicit trace equation. Here r₀ is the
truncation of the zero-fiber root. -/
theorem implicit_congruence (p r r₀ T T₀ D : ℤ) (n : ℕ)
    (hD : IsCoprime p D) (h : T - T₀ = (r - r₀) * D)
    (hT : p^n ∣ T) (hT₀ : p^n ∣ T₀) : p^n ∣ r - r₀ := by
  apply (hD.pow_left (m := n)).dvd_of_dvd_mul_right
  rw [← h]
  exact dvd_sub hT hT₀

/-- A nonzero leading coefficient determines the exact valuation when the
trace and the omitted Taylor terms have strictly greater valuation. -/
theorem leading_order (p z a c : ℤ) (e m : ℕ) (hp : Prime p)
    (ha : ¬ p ∣ a) (hc : ¬ p ∣ c)
    (h : p^(m*e+1) ∣ z - (p^e*a)^m*c) :
    p^(m*e) ∣ z ∧ ¬ p^(m*e+1) ∣ z := by
  obtain ⟨w, hw⟩ := h
  have hz : z = p^(m*e) * (a^m*c+p*w) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm e m, pow_succ] at hw
    linear_combination hw
  constructor
  · exact ⟨_, hz⟩
  · rintro ⟨v, hv⟩
    rw [hz, pow_succ, mul_assoc] at hv
    have hcanc := mul_left_cancel₀ (pow_ne_zero _ hp.ne_zero) hv
    have hd : p ∣ a^m*c := ⟨v-w, by linear_combination hcanc⟩
    rcases hp.dvd_or_dvd hd with h1 | h2
    · exact ha (hp.dvd_of_dvd_pow h1)
    · exact hc h2

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 5000 in
theorem rectangular_constant :
    (1644983075350615675852999124820502902808953962559517505294016:ℕ)^25
        * 52^16 < 29^1049 := by decide

/-- Convert the local certificate and the integer height bound into the
effective inequality for every exponent b >= 227. -/
theorem rectangular_bound (b e Z : ℕ) (hb : 227 ≤ b) (hZ : 0 < Z)
    (hdiv : 29^(min (135*e) b) ∣ Z) (hheight : Z^25 < 29^(16*b+1049)) :
    135*e < b ∧ 3375*e ≤ 16*b+1048 := by
  have hl := Nat.le_of_dvd hZ hdiv
  have hp : (29:ℕ)^(min (135*e) b * 25) < 29^(16*b+1049) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hl 25) hheight
  have hk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 29)).mp hp
  omega

theorem rectangular_endpoint (e : ℕ) (h : 3375*e ≤ 16*739+1048) : e ≤ 3 := by omega

end TraceAxisCertificate

#print axioms TraceAxisCertificate.implicit_congruence
#print axioms TraceAxisCertificate.leading_order
#print axioms TraceAxisCertificate.rectangular_constant
#print axioms TraceAxisCertificate.rectangular_bound
#print axioms TraceAxisCertificate.rectangular_endpoint
