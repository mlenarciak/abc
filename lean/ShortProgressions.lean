import Mathlib.Tactic

/-!
Numerical rigidity and the reciprocal trace for Note 100.
The order input is expressed at twice the half-integral weight.
-/

namespace ShortProgressions

/-- Both constant-term valuation bounds must be attained. -/
theorem squeeze {m r a b d θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 2*m ≤ d*θ) (hr : r ≤ d*(1-θ)) (he : 2*m+r=d+2*a+b) :
    2*m=d*θ ∧ r=d*(1-θ) ∧ a=0 ∧ b=0 := by
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

/-- The order forced by the missing odd monomial exceeds the height bound. -/
theorem missing {d m j t : ℕ} {θ : ℝ} (hj : j % 2 = 1)
    (hs : (j:ℝ)*(1-θ) < 1) (hm : 2*(m:ℝ) = (d:ℝ)*θ)
    (hw : 2*m ≤ 2*t+j) (hh : 2*(t:ℝ) ≤ ((d:ℝ)-j)*θ) : False := by
  have ht : 2*m+1 ≤ 2*t+j := by omega
  have hv : 2*(m:ℝ)+1 ≤ 2*(t:ℝ)+j := by exact_mod_cast ht
  linarith

theorem at_boundary {d m : ℕ} (hm : 2*(m:ℝ) = (d:ℝ)*(3/4)) :
    8 ∣ d ∧ (1:ℝ)*(1-3/4)<1 ∧ (3:ℝ)*(1-3/4)<1 := by
  have h : 8*(m:ℝ) = 3*d := by linarith
  have h' : 8*m = 3*d := by exact_mod_cast h
  exact ⟨by omega,by norm_num,by norm_num⟩

/-- The leading cost is strictly below the gain for every positive loss. -/
theorem gap {τ θ s ε lam : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hl : lam = s*τ*θ^2-ε) :
    τ*θ*(1-θ)/2 < (s*τ*θ-lam)/(2*s) := by
  rw [lt_div_iff₀ (by positivity : 0 < 2*s)]
  linarith

/-- The local content loss after truncating at the valuation of the modulus. -/
theorem clipped {q a r t : ℕ} (ht : 0 < t) (h : q ≤ r + t*a) :
    q ≤ r + t*min q a := by
  rcases le_total q a with v | v
  · rw [min_eq_left v]
    have hv : q ≤ t*q := by simpa using Nat.mul_le_mul_right q ht
    omega
  · rwa [min_eq_right v]

#print axioms squeeze
#print axioms missing
#print axioms at_boundary
#print axioms gap
#print axioms clipped

open Finset

/-- Vanishing of odd reciprocal traces given the coefficient identity from
the logarithmic derivative. Coefficients above the degree may be zero. -/
theorem reciprocal_odd {F : Type*} [Field F] (c b : ℕ → F) {s : ℕ}
    (hc : c 0 ≠ 0) (hodd : ∀ j ≤ s, j % 2 = 1 → c j = 0)
    (hrec : ∀ n ≤ s, 0 < n →
      c 0 * b n + (∑ j ∈ Ico 1 n, c j * b (n-j)) = -(n:F) * c n) :
    ∀ n ≤ s, n % 2 = 1 → b n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho
    have hz : (∑ j ∈ Ico 1 n, c j * b (n-j)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
      by_cases h : j % 2 = 1
      · rw [hodd j (by omega) h, zero_mul]
      · rw [ih (n-j) (by omega) (by omega) (by omega), mul_zero]
    have he := hrec n hn (by omega)
    rw [hz,add_zero,hodd n hn ho,mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hc

#print axioms reciprocal_odd


end ShortProgressions
