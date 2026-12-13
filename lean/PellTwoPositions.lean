import Mathlib

namespace PellTwoPositions

/-- Effect on the remainder CD modulo P of removing the first digit block. -/
theorem prefix_identity {A : Type*} [CommRing A] (i k s P D C c₀ d₀ : A)
    (hs : s^2 = 1) (hdet : P*c₀-d₀^2 = i^2)
    (hC : i^2*C = k^2*P+2*k*s*d₀+c₀) (hD : i*D = k*P+s*d₀) :
    i^3*C*D = P*(k^3*P+3*k^2*s*d₀+3*k*c₀) + s*c₀*d₀-2*k*i^2 := by
  calc
    i^3*C*D = (i^2*C)*(i*D) := by ring
    _ = _ := by
      rw [hC,hD]
      linear_combination 2*k*d₀^2*hs - 2*k*hdet

/-- Three exact identities after deleting two digits at arbitrary positions. -/
theorem remainders {A : Type*} [CommRing A] (g h n c d S P L c₀ d₀ u v J : A)
    (hS : S = c^2+g^2) (hG : L = g^2*h*P) (hL : L = n^2*S+2*d*n*c+d^2)
    (hC : h*c₀ = S) (hD : g*h*d₀ = n*S+d*c)
    (hv : P*v = c₀*d₀-u) (hJ : J = g*S-h*n*v) :
    L*J = g^2*h^2*n*u + g*d*S*(n*c+d) ∧
    L*(n*J-g*d*c) = g^2*h^2*n^2*u + g*d^2*(n*(g^2-c^2)-d*c) ∧
    L*(n*(n*J-g*d*c)+g*d^2) =
      g^2*h^2*n^3*u + g*d^2*(2*n^2*g^2+d*n*c+d^2) := by
  have hc : g^2*h^2*c₀*d₀ = g*S*(n*S+d*c) := calc
    _ = g*(h*c₀)*(g*h*d₀) := by ring
    _ = _ := by rw [hC,hD]
  have h₁ : L*J = g^2*h^2*n*u + g*d*S*(n*c+d) := calc
    _ = g*S*L - g^2*h^2*n*(P*v) := by rw [hJ,hG]; ring
    _ = _ := by rw [hv]; linear_combination g*S*hL - n*hc
  have h₂ : L*(n*J-g*d*c) = g^2*h^2*n^2*u + g*d^2*(n*(g^2-c^2)-d*c) := by
    linear_combination n*h₁ - g*d*c*hL + g*d^2*n*hS
  refine ⟨h₁, h₂, ?_⟩
  linear_combination n*h₂ + g*d^2*hL + g*d^2*n^2*hS

theorem remaining_trace (g i h Z : ℚ) (hg : g ≠ 0) (hi : i ≠ 0) (hh : h ≠ 0) :
    (g^2*i*Z/h)*(i^2*h*(Z^4+3*Z^2+1)/g^2)/i^3 + 2*(i*Z*(Z^2+2))/i =
      Z*(Z^4+5*Z^2+5) := by
  field_simp
  ring

theorem fifth_unit_difference {A : Type*} [CommRing A] (a b : A) (hab : a*b = 1) :
    a^5-b^5 = (a-b)^5 + 5*(a-b)^3 + 5*(a-b) := by
  linear_combination 5*(a^3-2*a^2*b+2*a*b^2-b^3+a-b)*hab

/-- The incompatible bounds in the first case of the size argument. -/
theorem first_exponents_impossible (a c : ℝ) (hs : 1/2 ≤ a+c)
    (hn : a ≤ 1/500+2*c) (hu : 3*c-5/500 ≤ 1/3+3/500) : False := by
  linarith

theorem third_exponents_impossible : (1/3+3/500 : ℝ) < 1/2-65/500 := by norm_num

/-- In the remaining case the integer multiple of n has exponent less
than that of n, at the uniform loss 1/500. -/
theorem final_multiple_exponent (a c g d : ℝ) (hg : g ≤ 1/500) (hd : d ≤ 3/500)
    (hs : 1/2 ≤ a+c) (hu : 2*c-a ≤ 1/3+8/500) :
    2*(g+d)+max (g+d+c-a) (3*g) < a := by
  rcases le_total (g+d+c-a) (3*g) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

def factor (z : ℕ) := z^4+5*z^2+5

private theorem no_prime_divisor (z p : ℕ) (hp : 0 < p)
    (ht : ∀ a : Fin p, factor a.val % p ≠ 0) : ¬ p ∣ factor z := by
  intro hd
  have h := (Nat.mod_modEq z p).symm
  have he : factor z ≡ factor (z%p) [MOD p] :=
    (((h.pow 4).add ((Nat.ModEq.refl 5).mul (h.pow 2))).add (Nat.ModEq.refl 5))
  have hr : factor z % p = factor (z%p) % p := he
  exact ht ⟨z%p, Nat.mod_lt _ hp⟩ (hr.symm.trans (Nat.mod_eq_zero_of_dvd hd))

/-- The factor left by the two-digit reduction has no possible prime
divisor in the exact benchmark trace. The finite residue tests use decide. -/
theorem forbidden_trace (z b : ℕ) : z*factor z ≠ 26*29^b := by
  have h₂ := no_prime_divisor z 2 (by decide) (by decide)
  have h₁₃ := no_prime_divisor z 13 (by decide) (by decide)
  have h₂₉ := no_prime_divisor z 29 (by decide) (by decide)
  have c₂ := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h₂
  have c₁₃ := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr h₁₃
  have c₂₉ := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 29)).mpr h₂₉
  have hc : Nat.Coprime (26*29^b) (factor z) :=
    (c₂.mul_left c₁₃).mul_left (c₂₉.pow_left b)
  intro h
  have hd : factor z ∣ 26*29^b := h ▸ dvd_mul_left _ _
  have hone := Nat.eq_one_of_dvd_coprimes hc hd (dvd_refl _)
  simp [factor] at hone

open Polynomial in
/-- The surviving line gives a rational positive Z. Monicity and the three
finite residue tests exclude that line at every benchmark exponent. -/
theorem forbidden_rational_trace (z : ℚ) (hz : 0 ≤ z) (b : ℕ) :
    z*(z^4+5*z^2+5) ≠ 26*(29:ℚ)^b := by
  intro he
  let target : ℤ := 26*29^b
  have htarget : (target : ℚ) = 26*(29:ℚ)^b := by
    simp [target]
  have hint : IsIntegral ℤ z := by
    refine ⟨X^5+C 5*X^3+C 5*X-C target, by monicity <;> norm_num, ?_⟩
    change aeval z (X^5+C 5*X^3+C 5*X-C target : ℤ[X]) = 0
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change z^5+5*z^3+5*z-(target : ℚ) = 0
    rw [htarget]
    linear_combination he
  obtain ⟨w, hw⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
  change (w : ℚ) = z at hw
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ w by exact_mod_cast hw.trans_ge hz)
  subst w
  subst z
  apply forbidden_trace a b
  unfold factor
  exact_mod_cast he

end PellTwoPositions
