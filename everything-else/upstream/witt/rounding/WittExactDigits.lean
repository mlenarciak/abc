import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import WittExactStair

/-!
# Decreasing base-p steps to the low residue

The increments are added in decreasing place value. Each step a → b
therefore satisfies 2b ≤ modulus + a, since a further step of the same
size fits under or at the next power.
-/

namespace ABCHeight.WittArc

variable {p T : ℕ} [Fact p.Prime]

lemma binomial_digit {q r : ℕ} (hq : ¬ p ∣ (T/p).choose q) (hr : r ≤ T%p) :
    ¬ p ∣ T.choose (r+p*q) := by
  have hp := (Fact.out : p.Prime)
  have ht := Nat.mod_lt T hp.pos
  have hlt : r < p := hr.trans_lt ht
  have hnd : ¬ p ∣ (T%p).choose r := by
    intro hd
    apply ht.not_ge
    apply hp.dvd_factorial.mp
    rw [← Nat.choose_mul_factorial_mul_factorial hr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  rw [Choose.choose_modEq_choose_mod_mul_choose_div_nat.dvd_iff (dvd_refl p),
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hp.pos,
    Nat.div_eq_of_lt hlt, zero_add, hp.dvd_mul]
  exact not_or.mpr ⟨hnd,hq⟩

theorem reach_binomial_halfway (e : ℕ) {P : ℕ → Prop} (h0 : P 0)
    (step : ∀ a b, a ≤ b → 2*b ≤ p^e+a → ¬ p ∣ T.choose b → P a → P b) :
    (¬ p ∣ T.choose (T%p^e)) ∧ P (T%p^e) := by
  have hp := (Fact.out : p.Prime)
  induction e generalizing T P with
  | zero =>
    rw [pow_zero,Nat.mod_one,Nat.choose_zero_right]
    exact ⟨hp.not_dvd_one,h0⟩
  | succ e ih =>
    let q := T/p%p^e
    have grow : ∀ a b, a ≤ b → 2*b ≤ p^e+a →
        ¬ p ∣ (T/p).choose b → P (p*a) → P (p*b) := by
      intro a b hab hc hd ha
      apply step _ _ (Nat.mul_le_mul_left _ hab) _ _ ha
      · rw [mul_left_comm 2 p b,pow_succ',← mul_add]
        exact Nat.mul_le_mul_left _ hc
      · simpa only [zero_add] using binomial_digit (T := T) hd (Nat.zero_le _)
    obtain ⟨hq,hb⟩ := ih (T := T/p) (P := fun a => P (p*a)) (by simpa) grow
    have small (r : ℕ) (hr : r ≤ T%p) : P (r+p*q) := by
      induction r with
      | zero => rw [zero_add]; exact hb
      | succ r ihr =>
        refine step _ _ (by omega) ?_ (binomial_digit hq hr) (ihr (by omega))
        have hs : q < p^e := Nat.mod_lt _ (pow_pos hp.pos _)
        have h1 := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hs)
        rw [Nat.mul_succ] at h1
        have h2 := Nat.mod_lt T hp.pos
        rw [pow_succ']
        omega
    have he : T%p^(e+1) = T%p+p*q := by
      rw [← Nat.mod_add_div (T%p^(e+1)) p,pow_succ',Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    rw [he]
    exact ⟨binomial_digit hq le_rfl,small _ le_rfl⟩

end ABCHeight.WittArc
