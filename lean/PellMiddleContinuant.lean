import Mathlib

namespace PellMiddleContinuant

/-- The three integral expressions used to remove the two exterior digits
of a Pell half-word. Denominators are cleared in the coefficient ring. -/
theorem three_integer_identities {A : Type*} [CommRing A]
    (g n c e S D P L t k J : A) (he : e^2 = 1) (hS : S = c^2+g^2)
    (hG : L = g^2*P) (hL : L = n^2*S+2*e*n*c+1) (hD : g*D = n*S+e*c)
    (hk : P*k = S*D-2*t) (hJ : J = g*S-n*k) :
    L*J = 2*g^2*n*t + g*S*(e*n*c+1) ∧
    L*(n*J-g*e*c) = 2*g^2*n^2*t + g*(n*(g^2-c^2)-e*c) ∧
    L*(n*(n*J-g*e*c)+g) = 2*g^2*n^3*t + g*(2*n^2*g^2+e*n*c+1) := by
  have hdiff : g*(g*P-n*D) = e*n*c+1 := by
    linear_combination -hG + hL - n*hD
  have hsum : P*J-2*n*t = S*(g*P-n*D) := by
    linear_combination P*hJ - n*hk
  have h₁ : L*J = 2*g^2*n*t + g*S*(e*n*c+1) := by
    linear_combination J*hG + g^2*hsum + g*S*hdiff
  have h₂ : L*(n*J-g*e*c) = 2*g^2*n^2*t + g*(n*(g^2-c^2)-e*c) := by
    linear_combination n*h₁ - g*e*c*hL + g*n*hS - 2*g*n*c^2*he
  refine ⟨h₁, h₂, ?_⟩
  linear_combination n*h₂ + g*hL + g*n^2*hS

theorem third_integer_ne_zero (n g w : ℤ) (hg : 0 < g) (hn : g < n) :
    n*w+g ≠ 0 := by
  intro h
  have hd : n ∣ g := ⟨-w, by linear_combination h⟩
  exact (not_le_of_gt hn) (Int.le_of_dvd hg hd)

private theorem small_multiple (n d : ℤ) (h : n ∣ d) (h₁ : -n < d) (h₂ : d < n) :
    d = 0 := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · have := Int.le_of_dvd (by omega : 0 < -d) (dvd_neg.mpr h)
    omega
  · exact hd
  · have := Int.le_of_dvd hd h
    omega

/-- In the large-n branch the sign and the ratio c/n are forced. -/
theorem ratio_rigidity (n g r e : ℤ) (he : e = 1 ∨ e = -1)
    (hr : 0 < r) (hgn : 2*g^2 < n) (hrn : 2*r < n)
    (hd : n ∣ r-e*g^2) : e = 1 ∧ r = g^2 := by
  rcases he with rfl | rfl
  · simp only [one_mul] at hd
    have := small_multiple n (r-g^2) hd (by nlinarith) (by nlinarith)
    exact ⟨rfl, by linarith⟩
  · have hpos : 0 < r-(-1)*g^2 := by nlinarith [sq_nonneg g]
    have := Int.le_of_dvd hpos hd
    nlinarith

theorem benchmark_power_transfer (x p g : ℕ) (hcut : x^3 ≤ p^4)
    (hp : p < 1300^6*g^12) : x < 1300^8*g^16 := by
  have h : p^4 < (1300^6*g^12)^4 := by gcongr
  have he : (1300^6*g^12)^4 = (1300^8*g^16)^3 := by ring
  rw [he] at h
  by_contra! ht
  have hrev : (1300^8*g^16)^3 ≤ x^3 := by gcongr
  omega

theorem first_benchmark_threshold : (10^19 : ℕ)^16 * 1300^8 < 29^227 := by norm_num

end PellMiddleContinuant
