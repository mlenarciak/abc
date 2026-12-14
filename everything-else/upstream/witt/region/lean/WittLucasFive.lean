import WittLucasLowerDigit

/-!
# The complete two-digit lower bound on both endpoint allowances

At h=3, every subdigit j of n with 2j+p⌊j/p⌋ < p² is forced as
excess. The low digit is essential for a sharp estimate.
-/

namespace ABCHeight.WittArc

variable {p b n m : ℕ} [Fact p.Prime]

def FiveBounds (p b n m : ℕ) : Prop :=
  p^2*b ≤ n ∧ p^2*b ≤ m ∧
  ∀ j, ¬ p ∣ n.choose j → twoDigitCost p j < p^2 → 5*(p^2*b)+j ≤ n+m

lemma LucasBounds.five (h : LucasBounds p 3 b n m) : FiveBounds p b n m := by
  obtain ⟨hn,hm,E,x,y,A,ht,hn',he,hc⟩ := h
  refine ⟨hn,hm,?_⟩
  change n+m=5*(p^2*b)+E at ht
  change n=p^2*b+(x+A) at hn'
  intro j hj hs
  rw [ht]
  apply Nat.add_le_add_left
  by_contra! hbad
  have hp := (Fact.out : p.Prime)
  have hj' : j < p^2 := by unfold twoDigitCost at *; omega
  have h2 : x ≤ y ∧ 2*x ≤ E := by
    have hu := hc 0 (by rw [Nat.choose_zero_right]; exact hp.not_dvd_one)
    rw [add_zero,zero_add,capacity_three,pow_succ'] at hu
    exact hu ((Nat.mul_lt_mul_of_pos_left
      ((twoDigitCost_mono p (by omega : x ≤ j)).trans_lt hs) hp.pos).trans_le (Nat.le_add_right ..))
  rw [hn',binomial_remove_residue _ _ hj',add_comm x A] at hj
  obtain ⟨u,r,hj,hu,hr⟩ := binomial_split hj
  have hr' : r ≤ x := by
    by_contra! h
    exact hr (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
  obtain ⟨t,hb,hl,hcost⟩ := lower_two_digit hu hr' (by rwa [hj]) (by omega)
  have hv := hc t hb
  rw [capacity_three,pow_succ',← mul_add] at hv
  have := hv (Nat.mul_lt_mul_of_pos_left (hcost.trans_le (by omega)) hp.pos)
  omega

end ABCHeight.WittArc
