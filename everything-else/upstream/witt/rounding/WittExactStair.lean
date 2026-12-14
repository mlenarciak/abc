import WittStretchSpec

/-!
# A sharper estimate by separating the coordinates below a cut

The mass below level j accounts for the complete low residue. If one
unit of mass from level h is missing, every position below j costs an
additional h-j units in the staircase.
-/

namespace ABCHeight.WittArc

open Finset

def belowWt (p j : ℕ) (d : Exp) :=
  ∑ t ∈ d.support, if t < j then p^t * d t else 0

lemma belowWt_split (p j : ℕ) (d : Exp) :
    ∃ c : ℕ, wt p d = belowWt p j d + p^j*c := by
  refine ⟨∑ t ∈ d.support, if j ≤ t then p^(t-j)*d t else 0, ?_⟩
  rw [belowWt,mul_sum,← Finset.sum_add_distrib,wt,Finsupp.sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : t < j
  · simp [ht,Nat.not_le.mpr ht]
  · simp only [ite_eq_right ht,ite_eq_left (le_of_not_gt ht),zero_add]
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (le_of_not_gt ht)]

lemma belowWt_le_stair {h j : ℕ} (hj : j ≤ h) (p : ℕ) (d : Exp) :
    belowWt p h d + (h-j)*belowWt p j d ≤ stairWt p h d := by
  rw [belowWt,belowWt,mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro t _
  change _ ≤ (h-t)*p^t*d t
  rw [mul_assoc]
  by_cases ht : t < j
  · rw [ite_eq_left (lt_of_lt_of_le ht hj),ite_eq_left ht,← one_add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [ite_eq_right ht,mul_zero,add_zero]
  split
  · next hlt => exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hlt)
  · exact Nat.zero_le _

lemma stair_le_belowWt (p h : ℕ) (d : Exp) :
    stairWt p h d ≤ h*belowWt p h d := by
  rw [belowWt,mul_sum]
  apply sum_le_sum
  intro t _
  change (h-t)*p^t*d t ≤ _
  rw [mul_assoc]
  split
  · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · next ht => rw [Nat.sub_eq_zero_of_le (le_of_not_gt ht),zero_mul,mul_zero]

lemma stair_at_cut {p h j z r y : ℕ} {d : Exp}
    (hp : 0 < p) (hj : j ≤ h) (room : j ≤ p^(h-j))
    (hr : p*r < p^j)
    (hw : wt p d = p^h*z + p*r)
    (hs : stairWt p h d + p*y = (h+1)*(p*r)) :
    r ≤ y := by
  obtain ⟨c,hc⟩ := belowWt_split p h d
  rw [add_mul,one_mul] at hs
  rcases le_or_gt z c with hle|hlt
  · have := Nat.mul_le_mul_left (p^h) hle
    have hu := (stair_le_belowWt p h d).trans
      (Nat.mul_le_mul_left _ (show belowWt p h d ≤ p*r by omega))
    exact Nat.le_of_mul_le_mul_left (by omega : p*r ≤ p*y) hp
  obtain ⟨b,hb⟩ := belowWt_split p j d
  have hx : p*r ≤ belowWt p j d := by
    have hd := congrArg (· % p^j) (hw.symm.trans hb)
    rw [show p^h*z=p^j*(p^(h-j)*z) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hj],
      Nat.mul_add_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr] at hd
    exact hd.le.trans (Nat.mod_le ..)
  have hc' := Nat.mul_le_mul_left (p^h) (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at hc'
  have hu := belowWt_le_stair hj p d
  have hv := Nat.mul_le_mul_left (h-j) hx
  have hjr : j*(p*r) < p^h := by
    have hh := (Nat.mul_le_mul_right (p*r) room).trans_lt
      (Nat.mul_lt_mul_of_pos_left hr (pow_pos hp _))
    rwa [← pow_add,Nat.sub_add_cancel hj] at hh
  rw [Nat.sub_mul h j (p*r)] at hv
  omega

end ABCHeight.WittArc
