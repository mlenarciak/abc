import WittExactStair

/-!
# The maximum opposite weight under an ordinary allowance

Each unit of ordinary weight supported in coordinate t contributes to
each of the t+1 nested levels. Counting the available units above a cut
gives the exact integral capacity left in the lower h coordinates.
-/

namespace ABCHeight.WittArc

open Finset

def lowerCapacity (p h r : ℕ) : ℕ := ∑ t ∈ range h, p^t * (r / p^t)

lemma lowerCapacity_mono {a b : ℕ} (p h : ℕ) (hab : a ≤ b) :
    lowerCapacity p h a ≤ lowerCapacity p h b :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.div_le_div_right hab)

lemma stair_sum (p h : ℕ) (e : Exp) :
    stairWt p h e = belowWt p h e + ∑ t ∈ range h, belowWt p t e := by
  induction h with
  | zero => simp [stairWt,stair,belowWt]
  | succ h ih =>
    rw [sum_range_succ,← add_assoc,add_right_comm,add_assoc,← ih]
    unfold stairWt belowWt
    rw [Finsupp.sum,Finsupp.sum,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold stair
    split
    · next ht =>
      rw [show h+1-t=1+(h-t) by omega,add_mul,one_mul,add_mul]
    · next ht =>
      rw [Nat.sub_eq_zero_of_le (by omega : h+1 ≤ t),
        Nat.sub_eq_zero_of_le (by omega : h ≤ t),zero_add]

lemma lowerCapacity_stair {p h r k : ℕ} {e : Exp}
    (hw : wt p e = p^h*k+r) :
    belowWt p h e+h*r ≤ stairWt p h e + lowerCapacity p h r := by
  rw [stair_sum,lowerCapacity,add_assoc,← sum_add_distrib]
  apply Nat.add_le_add_left
  conv_lhs => rw [← card_range h,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht => ?_
  have hle : t ≤ h := (mem_range.mp ht).le
  obtain ⟨c,hc⟩ := belowWt_split p t e
  have he := congrArg (· % p^t) (hw.symm.trans hc)
  rw [show p^h*k=p^t*(p^(h-t)*k) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hle],
    Nat.mul_add_mod,Nat.add_mul_mod_self_left] at he
  exact (Nat.mod_add_div r (p^t)).symm.le.trans
    (Nat.add_le_add_right (he.le.trans (Nat.mod_le ..)) _)

lemma first_stair {p h r k D : ℕ} {e : Exp}
    (hw : wt p e = p^h*k+r)
    (hs : stairWt p h e + D = (h+1)*(p^h*k+r))
    (hD : (h+1)*(p^h*k) ≤ D) (hm : D < (h+1)*(p^h*k)+r) :
    p^h + (D - (h+1)*(p^h*k)) ≤ lowerCapacity p h r := by
  have ha := stair_le_belowWt p h e
  have hb := lowerCapacity_stair hw
  obtain ⟨c,hc⟩ := belowWt_split p h e
  rw [mul_add,add_mul h 1 r,one_mul] at hs
  have hk : c < k := by
    by_contra! hck
    have := Nat.mul_le_mul_left (p^h) hck
    have := Nat.mul_le_mul_left h (show belowWt p h e ≤ r by omega)
    omega
  have hc' := Nat.mul_le_mul_left (p^h) (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at hc'
  omega

end ABCHeight.WittArc
