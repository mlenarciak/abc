import WittLucasUpper

/-!
# Two-digit binomial coefficients and the capacity at h=3
-/

namespace ABCHeight.WittArc

open Finset
variable {p a u : ℕ} [Fact p.Prime]

lemma binomial_below_prime (ha : a < p) :
    (¬ p ∣ a.choose u) ↔ u ≤ a := by
  constructor
  · intro hn
    by_contra! h
    exact hn (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
  · intro hu hd
    apply ha.not_ge
    apply (Fact.out : p.Prime).dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial hu]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _

lemma binomial_two_digits (a : ℕ) (hu : u < p^2) :
    (¬ p ∣ a.choose u) ↔ u/p ≤ a/p%p ∧ u%p ≤ a%p := by
  have hp := (Fact.out : p.Prime)
  have hc : u/p < p := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    simpa only [sq] using hu
  rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl p),hp.dvd_mul,
    not_or,binomial_below_prime (Nat.mod_lt _ hp.pos)]
  rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl p),
    Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hc,Nat.choose_zero_right,mul_one,
    binomial_below_prime (Nat.mod_lt _ hp.pos),and_comm]

def twoDigitCost (p v : ℕ) : ℕ := 2*v+p*(v/p)

lemma twoDigitCost_mono (p : ℕ) {u v : ℕ} (h : u ≤ v) :
    twoDigitCost p u ≤ twoDigitCost p v :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (Nat.div_le_div_right h))

lemma capacity_three (v : ℕ) :
    lowerCapacity p 3 (p*v) = p*twoDigitCost p v := by
  have hp := (Fact.out : p.Prime).pos
  rw [lowerCapacity,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,
    pow_zero,Nat.div_one,one_mul,zero_add,pow_one,Nat.mul_div_cancel_left _ hp,sq,
    Nat.mul_div_mul_left _ _ hp,twoDigitCost]
  ring

lemma binomial_remove_residue (a b : ℕ) (hu : u < p^2) :
    (¬ p ∣ (p^2*b+a).choose u) ↔ ¬ p ∣ a.choose u := by
  have hp := (Fact.out : p.Prime).pos
  rw [binomial_two_digits _ hu,binomial_two_digits _ hu,sq,mul_assoc,add_comm (p*_),
    Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]

end ABCHeight.WittArc
