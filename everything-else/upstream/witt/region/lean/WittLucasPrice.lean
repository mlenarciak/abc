import WittLucasFive

/-!
# An explicit price for an arbitrary pair of low digits
-/

namespace ABCHeight.WittArc

variable {p b n m u v : ℕ} [Fact p.Prime]

def fivePrice (p n : ℕ) : ℕ :=
  let c := (p-1)/3
  let d := (p^2-1-3*p*c)/2
  if n/p%p < c then p*(n/p%p)+n%p else p*c+min (n%p) d

lemma FiveBounds.box (h : FiveBounds p b n m)
    (hu : u ≤ n/p%p) (hv : v ≤ n%p)
    (hc : 3*p*u+2*v < p^2) :
    5*(p^2*b)+(p*u+v) ≤ n+m := by
  have hp := (Fact.out : p.Prime).pos
  have hv' := hv.trans_lt (Nat.mod_lt n hp)
  have he : (p*u+v)/p = u := by
    rw [add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hv',zero_add]
  have hmod : (p*u+v)%p = v := by
    rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv']
  have ht : 3*p*u=3*(p*u) := mul_assoc ..
  refine h.2.2 _ ?_ ?_
  · rw [binomial_two_digits _ (by omega : p*u+v < p^2),he,hmod]
    exact ⟨hu,hv⟩
  · rw [twoDigitCost,he]
    omega

lemma FiveBounds.price (h : FiveBounds p b n m) :
    5*(p^2*b)+fivePrice p n ≤ n+m := by
  let c := (p-1)/3
  let d := (p^2-1-3*p*c)/2
  have hp := (Fact.out : p.Prime).pos
  have hpc : 3*p*c < p^2 := by
    rw [mul_comm 3 p,mul_assoc,sq]
    apply Nat.mul_lt_mul_of_pos_left _ hp
    unfold c
    omega
  unfold fivePrice
  change 5*(p^2*b)+(if n/p%p < c then p*(n/p%p)+n%p else p*c+min (n%p) d) ≤ n+m
  split
  · next hlt =>
    apply h.box le_rfl le_rfl
    have hu := Nat.mul_le_mul_left (3*p) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hu
    have := Nat.mod_lt n hp
    omega
  · next hge =>
    apply h.box (le_of_not_gt hge) (min_le_left ..)
    unfold d
    omega

end ABCHeight.WittArc
