import WittPentIntervals

/-! # Multiplication by endpoint pairs gives every positive top exponent -/

noncomputable section
namespace ABCHeight.WittArc.Pent

def Region (p b n m : ℕ) : Prop :=
  p^2*b ≤ n ∧ p^2*b ≤ m ∧ 5*(p^2*b)+fivePrice p n ≤ n+m

variable {k : Type*} [Field k] {p b n m : ℕ} [Fact p.Prime] [CharP k p] [Infinite k]

lemma of_region (hb : 0 < b) (H : Region p b n m) : Pair k p b n m := by
  have hp := (Fact.out : p.Prime).pos
  induction b generalizing n m with
  | zero => omega
  | succ b ih =>
    obtain ⟨hn,hm,ht⟩ := H
    rw [Nat.mul_succ] at hn hm ht
    by_cases hz : b=0
    · subst b
      simp only [mul_zero,zero_add] at hn hm ht
      exact one_pair hn hm ht
    have hl : p^2 ≤ p^2*b := Nat.le_mul_of_pos_right _ (by omega)
    by_cases hs : p^2*b+4*p^2 ≤ n
    · let n' := n-4*p^2
      let m' := m-p^2
      have ha : n=n'+4*p^2 := by unfold n'; omega
      have hc : m=m'+p^2 := by unfold m'; omega
      have he : fivePrice p n = fivePrice p n' := by
        rw [ha,mul_comm 4 _,price_translate _ _ _ hp]
      have h := ih (by omega) (n := n') (m := m') ⟨by omega,by omega,by omega⟩
      exact (h.mul first_base.swap).mono ha.ge hc.ge
    · have hsm : p^2*b+4*p^2 ≤ m := by omega
      let n' := n-p^2
      let m' := m-4*p^2
      have ha : n=n'+p^2 := by unfold n'; omega
      have hc : m=m'+4*p^2 := by unfold m'; omega
      have he : fivePrice p n = fivePrice p n' := by
        rw [ha]
        simpa only [mul_one] using price_translate p 1 n' hp
      have h := ih (by omega) (n := n') (m := m') ⟨by omega,by omega,by omega⟩
      exact (h.mul first_base).mono ha.ge hc.ge

end ABCHeight.WittArc.Pent
