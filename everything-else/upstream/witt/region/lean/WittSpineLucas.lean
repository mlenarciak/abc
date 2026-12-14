import WittSpineSplit
import WittExactDigits

/-! # Picking a prescribed high digit while retaining admissible low digits -/

namespace ABCHeight.WittArc.Spine

variable {p d n j i c : ℕ} [Fact p.Prime]

lemma digits (d : ℕ) :
    (¬ p ∣ n.choose j) ↔
      (¬ p ∣ (n%p^d).choose (j%p^d)) ∧ (¬ p ∣ (n/p^d).choose (j/p^d)) := by
  have hp := (Fact.out : p.Prime)
  induction d generalizing n j with
  | zero => simp [Nat.mod_one,hp.not_dvd_one]
  | succ d ih =>
    have step (N J : ℕ) : (¬ p ∣ N.choose J) ↔
        (¬ p ∣ (N%p).choose (J%p)) ∧ (¬ p ∣ (N/p).choose (J/p)) := by
      rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl p),
        hp.dvd_mul, not_or]
    rw [step n j,propext (ih (n := n/p) (j := j/p)),step (n%p^(d+1)) (j%p^(d+1)),pow_succ',
      Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,and_assoc]

lemma small_digits (hj : j < p^d) :
    (¬ p ∣ n.choose j) ↔ (¬ p ∣ (n%p^d).choose j) := by
  have hp := (Fact.out : p.Prime)
  rw [digits d, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj,
    Nat.choose_zero_right, and_iff_left hp.not_dvd_one]

lemma lift_digits (hi : i*p^d ≤ n) (hc : c ≤ n/p^d%p) (hj : j < p^d)
    (h : ¬ p ∣ (n-i*p^d).choose j) :
    ¬ p ∣ n.choose (c*p^d+j) := by
  have hp := (Fact.out : p.Prime)
  have he : (n-i*p^d)%p^d = n%p^d := by
    conv => rhs; rw [← Nat.sub_add_cancel hi, Nat.add_mul_mod_self_right]
  rw [small_digits hj,he] at h
  have hc' : ¬ p ∣ (n/p^d).choose c := by
    have hu : ¬ p ∣ ((n/p^d)/p).choose 0 := by
      rw [Nat.choose_zero_right]; exact hp.not_dvd_one
    simpa using binomial_digit hu hc
  rw [digits d, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_right _ _ (pow_pos hp.pos _), Nat.div_eq_of_lt hj, zero_add]
  exact ⟨h,hc'⟩

end ABCHeight.WittArc.Spine
