import Mathlib

namespace WeightedOctic

def Q (X Y : ℤ) : ℤ :=
  16807*X^6 - 139258*X^5*Y + 510041*X^4*Y^2 - 1084076*X^3*Y^3
  + 1475817*X^2*Y^4 - 1340730*X*Y^5 + 823543*Y^6

theorem quotient_identity (X Y : ℤ) :
    7^7*(Y-X)^8 + 8^8*X*Y^7 = (7*X+Y)^2*Q X Y := by unfold Q; ring

theorem exact_double (X : ℤ) : Q X (-7*X) = 123363917824*X^6 := by unfold Q; ring

theorem weighted_identity (a c : ℤ) :
    (7*(c^8-a^8))^8 + 7*(8*a*c^7)^8 = 7*(7*a^8+c^8)^2*Q (a^8) (c^8) := by
  calc
    _ = 7*(7^7*(c^8-a^8)^8 + 8^8*a^8*(c^8)^7) := by ring
    _ = _ := by rw [quotient_identity]; ring

theorem quotient_pos {a c : ℤ} (ha : 0 < a) (hac : a < c) : 0 < Q (a^8) (c^8) := by
  have hc : 0 < c := lt_trans ha hac
  have hid := weighted_identity a c
  have hleft : 0 < (7*(c^8-a^8))^8 + 7*(8*a*c^7)^8 := by positivity
  rw [hid] at hleft
  exact pos_of_mul_pos_right hleft (by positivity)

theorem scaled_gcd {a c : ℕ} (h : a ≤ c) (hp : a.Coprime c) :
    Nat.gcd (7*(c^8-a^8)) (8*(a*c^7)) ∣ 56 := by
  have hpow : a^8 ≤ c^8 := Nat.pow_le_pow_left h _
  have cop : (c^8-a^8).Coprime (a*c^7) := by
    have hh := hp.pow_left 8 |>.pow_right 8
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_sub_self_left hpow).mpr hh.symm).of_dvd_right (dvd_pow_self a (by decide : 8 ≠ 0))
    · exact (((Nat.coprime_self_sub_left hpow).mpr hh).of_dvd_right (dvd_pow_self c (by decide : 8 ≠ 0))).pow_right _
  let D := Nat.gcd (7*(c^8-a^8)) (8*(a*c^7))
  have h1 : D ∣ 56*(c^8-a^8) := (Nat.gcd_dvd_left _ _).trans ⟨8, by ring⟩
  have h2 : D ∣ 56*(a*c^7) := (Nat.gcd_dvd_right _ _).trans ⟨7, by ring⟩
  simpa [Nat.gcd_mul_left, cop.gcd_eq_one] using Nat.dvd_gcd h1 h2

theorem raw_height (a c : ℕ) :
    c^8 ≤ max (7*(c^8-a^8)) (8*(a*c^7)) := by
  by_cases hsmall : 2*a ≤ c
  · have hh := Nat.pow_le_pow_left hsmall 8
    rw [mul_pow] at hh
    exact le_trans (by omega : c^8 ≤ 7*(c^8-a^8)) (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    calc
      c^8 = c*c^7 := by ring
      _ ≤ (8*a)*c^7 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end WeightedOctic

#print axioms WeightedOctic.quotient_identity
#print axioms WeightedOctic.exact_double
#print axioms WeightedOctic.weighted_identity
#print axioms WeightedOctic.quotient_pos
#print axioms WeightedOctic.scaled_gcd
#print axioms WeightedOctic.raw_height
