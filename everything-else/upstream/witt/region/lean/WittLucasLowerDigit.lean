import WittLucasDigits

/-!
# Absorbing the shift at length five

For a target j=r+u with r≤x and j>2x one may lower u, preserving
its digit restrictions, until the shifted argument has small capacity.
The last case uses the congruence of the cost modulo p at a multiple of p.
-/

namespace ABCHeight.WittArc

variable {p a u r x : ℕ} [Fact p.Prime]

lemma lower_two_digit (hu : ¬ p ∣ a.choose u) (hr : r ≤ x)
    (hj : twoDigitCost p (u+r) < p^2) (hx : 2*x < u+r) :
    ∃ t, ¬ p ∣ a.choose t ∧ u+r ≤ t+2*x ∧ twoDigitCost p (x+t) < p^2+x := by
  have hp := (Fact.out : p.Prime).pos
  have hu' : u < p^2 := by unfold twoDigitCost at *; omega
  obtain ⟨hhi,hlo⟩ := (binomial_two_digits a hu').mp hu
  let v := u+r-x
  have hv : v ≤ u := by unfold v; omega
  have hv' : x+v = u+r := by unfold v; omega
  have hdiv : v/p ≤ u/p := Nat.div_le_div_right hv
  have hzero (c : ℕ) (hc : p*c ≤ u) (hc' : c ≤ u/p) : ¬ p ∣ a.choose (p*c) := by
    rw [binomial_two_digits a (hc.trans_lt hu'),Nat.mul_div_cancel_left _ hp,
      Nat.mul_mod_right]
    exact ⟨hc'.trans hhi,Nat.zero_le _⟩
  have hvd := Nat.mod_add_div v p
  have hud := Nat.mod_add_div u p
  have hm := Nat.mod_lt v hp
  by_cases hb : v/p = u/p
  · have hh : v%p ≤ u%p := by rw [hb] at hvd; omega
    refine ⟨v,(binomial_two_digits a (hv.trans_lt hu')).mpr
      ⟨hdiv.trans hhi,hh.trans hlo⟩,by omega,?_⟩
    rw [hv']
    exact hj.trans_le (Nat.le_add_right ..)
  by_cases hc : p ≤ x
  · refine ⟨p*(v/p),hzero _ (by omega) hdiv,by omega,?_⟩
    have hh := twoDigitCost_mono p (show x+p*(v/p) ≤ u+r by omega)
    exact (hh.trans_lt hj).trans_le (Nat.le_add_right ..)
  refine ⟨p*(u/p),hzero _ (by omega) le_rfl,?_,?_⟩
  · have he := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (by omega : v/p < u/p))
    rw [Nat.mul_succ] at he
    omega
  · have hh := twoDigitCost_mono p (show p*(u/p) ≤ u+r by omega)
    unfold twoDigitCost at hh hj ⊢
    rw [Nat.mul_div_cancel_left _ hp] at hh
    have hl : p*(3*(u/p)) < p*p := by
      rw [mul_left_comm p 3,← sq]
      omega
    have ht := Nat.mul_le_mul_left p
      (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hl))
    rw [Nat.mul_succ,mul_left_comm p 3,← sq] at ht
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega : x < p),zero_add]
    omega

end ABCHeight.WittArc
