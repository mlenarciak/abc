import WittBivariate

/-!
# Specialization after clearing a denominator

An identity `t^D G(t) F(t) = t^S P(t)` with `G(0) = 1` controls the low
coefficients of `F`. If `D > S` the relevant assertion is `P(0) = 0`.
-/

noncomputable section

open Polynomial
namespace ABCHeight.WittArc

variable {k : Type*} [Field k]

def AtOrder (D S : ℕ) (F : k[X]) (c : k) : Prop :=
  (∀ r, r + D < S → F.coeff r = 0) ∧
  (if D ≤ S then F.coeff (S-D) else 0) = c

theorem atOrder_of_eq {D S : ℕ} {F G P : k[X]} (hg : G.eval 0 = 1)
    (he : X^D * (F * G) = X^S * P) :
    AtOrder D S F (P.eval 0) := by
  rcases le_or_gt D S with h | h
  · have he' : F * G = X^(S-D) * P := by
      apply mul_left_cancel₀ (pow_ne_zero D (X_ne_zero (R := k)))
      rw [← mul_assoc _ _ P, ← pow_add, Nat.add_sub_of_le h, he]
    have hc : IsCoprime X G := by
      have hd : X ∣ 1 - G := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_one, hg, sub_self]
      obtain ⟨Q, hq⟩ := hd
      exact ⟨Q, 1, by rw [mul_comm Q X, ← hq, one_mul, sub_add_cancel]⟩
    have hd : X^(S-D) ∣ F := hc.pow_left.dvd_of_dvd_mul_right ⟨P, he'⟩
    refine ⟨fun r hr => X_pow_dvd_iff.mp hd r (by omega), ?_⟩
    rw [ite_eq_left h]
    obtain ⟨Q, hq⟩ := hd
    rw [hq, mul_assoc] at he'
    have hqg := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) he'
    rw [← hqg, eval_mul, hg, mul_one, hq, mul_comm, ← coeff_zero_eq_eval_zero]
    simpa only [zero_add] using coeff_mul_X_pow Q (S-D) 0
  · have he' : P = X^(D-S) * (F * G) := by
      apply mul_left_cancel₀ (pow_ne_zero S (X_ne_zero (R := k)))
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, he]
    exact ⟨fun _ hr => by omega, by rw [ite_eq_right (not_le.mpr h), he', eval_mul,
      eval_pow, eval_X, zero_pow (Nat.sub_pos_of_lt h).ne', zero_mul]⟩

theorem eq_on_chart [Infinite k] {F G a g : k[X]} (ha : a.eval 0 = 1) (hg : g.eval 0 = 1)
    (he : ∀ b : k, b ≠ 0 → g.eval b ≠ 0 → a.eval b ≠ 0 → F.eval b = G.eval b) :
    F = G := by
  have ha0 : a ≠ 0 := fun h => by rw [h, eval_zero] at ha; exact zero_ne_one ha
  have hg0 : g ≠ 0 := fun h => by rw [h, eval_zero] at hg; exact zero_ne_one hg
  have ht := ((Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0)).sdiff
    ((finite_setOfPred_isRoot hg0).union (finite_setOfPred_isRoot ha0))
  apply eq_of_infinite_eval_eq
  exact ht.mono fun b hb => he b hb.1.2 (fun z => hb.2 (.inl z)) (fun z => hb.2 (.inr z))

end ABCHeight.WittArc
