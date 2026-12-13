import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
Perfect-power consequences of exact common sums of exponents.
The Fermat step enters as a bound on the common gcd.
-/

namespace ResonancePowers

/-- Two shared sums bound the product, with just the triple gcd left. -/
theorem product_dvd (a b c : ℕ) :
    a * b * c ∣ Nat.gcd (Nat.gcd a b) c * Nat.lcm a b * Nat.lcm b c := by
  by_cases hb : b = 0
  · simp [hb]
  have h : Nat.lcm (Nat.gcd a b) (Nat.gcd b c) ∣ b :=
    Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have he : Nat.gcd (Nat.gcd a b) (Nat.gcd b c) = Nat.gcd (Nat.gcd a b) c := by
    rw [← Nat.gcd_assoc, Nat.gcd_eq_left (Nat.gcd_dvd_right a b)]
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ hb
  calc
    _ = Nat.gcd (Nat.gcd a b) c * b * (Nat.lcm a b * Nat.lcm b c) := by ring
    _ = Nat.gcd a b * Nat.gcd b c * k * (Nat.lcm a b * Nat.lcm b c) := by
      conv_lhs => lhs; rhs; rw [hk]
      conv_lhs => lhs; rw [← mul_assoc, ← he, Nat.gcd_mul_lcm]
    _ = (Nat.gcd a b * Nat.lcm a b) * (Nat.gcd b c * Nat.lcm b c) * k := by ring
    _ = _ := by rw [Nat.gcd_mul_lcm, Nat.gcd_mul_lcm]; ring

theorem product_le (a b c s t : ℕ) (hs : 0 < s) (ht : 0 < t)
    (has : a ∣ s) (hbs : b ∣ s) (hbt : b ∣ t) (hct : c ∣ t)
    (h : Nat.gcd (Nat.gcd a b) c ≤ 2) :
    a * b * c ≤ 2 * s * t := by
  have ha := Nat.pos_of_dvd_of_pos has hs
  have hb := Nat.pos_of_dvd_of_pos hbs hs
  have hc := Nat.pos_of_dvd_of_pos hct ht
  have hg := Nat.gcd_pos_of_pos_left c (Nat.gcd_pos_of_pos_left b ha)
  have hu := Nat.lcm_pos ha hb
  have hv := Nat.lcm_pos hb hc
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hg hu) hv)
    (product_dvd a b c)).trans (Nat.mul_le_mul (Nat.mul_le_mul h
      (Nat.le_of_dvd hs (Nat.lcm_dvd has hbs))) (Nat.le_of_dvd ht (Nat.lcm_dvd hbt hct)))

end ResonancePowers

#print axioms ResonancePowers.product_le
