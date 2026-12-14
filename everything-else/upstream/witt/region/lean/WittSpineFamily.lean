import WittSpineSingle

/-! # A family with a closed expression for the whole region -/

namespace ABCHeight.WittArc

open Spine
variable {k : Type*} [Field k] {p b h r n m c : ℕ}
    [Fact p.Prime] [CharP k p] [Infinite k]

lemma capacity_family (hh : 2 ≤ h) (he : h*c = p+1) :
    lowerCapacity p h (p*(p^(h-2)*c-1)) < p^h ∧
    p^h ≤ lowerCapacity p h (p*(p^(h-2)*c)) := by
  have hp := (Fact.out : p.Prime)
  have hc : 0 < c := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at he; omega
  obtain ⟨d,rfl⟩ : ∃ d, h = d+2 := ⟨h-2,by omega⟩
  let Q := p^(d+1)
  have hQ : 0 < Q := pow_pos hp.pos _
  have hpQ : p ≤ Q := by
    unfold Q
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ d+1 by omega)
  have hl : p*(p^(d+2-2)*c) = Q*c := by
    rw [Nat.add_sub_cancel,← mul_assoc,← pow_succ']
  have hi : p^(d+2) = p*Q := pow_succ' _ _
  rw [Nat.mul_sub,hl,mul_one,hi]
  constructor
  · have hj : Q*c-p = Q-p+Q*(c-1) := by
      rw [Nat.mul_sub,mul_one]
      have := Nat.le_mul_of_pos_right Q hc
      omega
    have hj' : Q-p < Q := Nat.sub_lt hQ hp.pos
    rw [hj,capacity_decomp]
    change lowerCapacity p (d+1) ((Q-p+Q*(c-1))%Q) +
      (d+2)*(Q*((Q-p+Q*(c-1))/Q)) < p*Q
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj',Nat.add_mul_div_left _ _ hQ,
      Nat.div_eq_of_lt hj',zero_add]
    have hu := (cap_bound p (d+1) (Q-p)).trans_lt
      (Nat.mul_lt_mul_of_pos_left hj' (Nat.succ_pos d))
    have ht : (d+1)*Q+(d+2)*(Q*(c-1)) = p*Q := by
      rw [mul_comm Q (c-1),← mul_assoc (d+2),← add_mul,Nat.mul_sub,mul_one,he]
      have hw : d+2 ≤ p+1 := by rw [← he]; exact Nat.le_mul_of_pos_right _ hc
      rw [show d+1+(p+1-(d+2))=p by omega]
    omega
  · rw [capacity_decomp]
    change p*Q ≤ lowerCapacity p (d+1) ((Q*c)%Q) + (d+2)*(Q*(Q*c/Q))
    rw [Nat.mul_div_cancel_left _ hQ,mul_comm Q c,← mul_assoc (d+2),he,Nat.succ_mul]
    omega

/-- For every divisor h ≥ 2 of p+1 the digit to clip is the top
one below the complete period. -/
theorem divisor_frontier (hh : 2 ≤ h) (he : h*c = p+1)
    (hb : 0 < b) (hr : r < p) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧
      (h+2)*(p^(h-1)*b) + clip p (h-2) c ((n-r)/p) ≤ (n-r)/p + (m-r)/p := by
  have hc : 0 < c := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,mul_zero] at he; omega
  have hc' : c ≤ p := by
    have := Nat.mul_le_mul_right c hh
    rw [he] at this
    omega
  obtain ⟨hl,hu⟩ := capacity_family hh he
  exact one_digit_iff (by omega) hc hc' hl hu hb hr

end ABCHeight.WittArc
