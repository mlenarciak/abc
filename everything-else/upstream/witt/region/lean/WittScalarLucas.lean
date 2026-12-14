import WittTopExamples

/-! # The padded coefficient for the scalar separation problem -/

namespace ABCHeight.WittArc.Scalar

open Spine
variable {p a r q t j s : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma bin_le (h : ¬ p ∣ r.choose a) : a ≤ r := by
  by_contra! hbad
  exact h (by rw [Nat.choose_eq_zero_of_lt hbad]; exact dvd_zero _)

lemma complement (hs : r < p^s) (ha : ¬ p ∣ r.choose a) :
    ¬ p ∣ (p^s-1-r+a).choose a := by
  have hp := (Fact.out : p.Prime)
  induction s generalizing r a with
  | zero =>
    rw [pow_zero] at hs
    have := bin_le ha
    rw [show r=0 by omega, show a=0 by omega,Nat.choose_zero_right]
    exact hp.not_dvd_one
  | succ s ih =>
    have hr := Nat.mod_lt r hp.pos
    have hu := Nat.mod_lt a hp.pos
    have hq : r / p < p^s := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [← pow_succ])
    rw [digits 1,pow_one,binomial_below_prime hr] at ha
    have hc := ih hq ha.2
    have hsmall : p-1-r%p+a%p < p := by omega
    have he : p^(s+1)-1-r+a = (p-1-r%p+a%p)+(p^s-1-r/p+a/p)*p := by
      have n1 := Nat.mod_add_div r p
      have n2 := Nat.mod_add_div a p
      rw [mul_comm p] at n1 n2
      have n3 := Nat.mul_le_mul_right p hq
      rw [pow_succ, Nat.add_mul,Nat.sub_mul,Nat.sub_mul,one_mul]
      change (r / p + 1) * p ≤ _ at n3
      rw [add_mul,one_mul] at n3
      omega
    rw [he,digits 1,pow_one,Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsmall,
      Nat.add_mul_div_right _ _ hp.pos,Nat.div_eq_of_lt hsmall,zero_add,
      binomial_below_prime hsmall]
    exact ⟨by omega,hc⟩

lemma padded (hq : q < t*p^s) (hu : ¬ p ∣ (t-1).choose (q/p^s))
    (hj : j < p^s) (hbin : ¬ p ∣ q.choose j) :
    ¬ p ∣ (p^(t+s)-t*p^s+q).choose (q-j) := by
  have hp := (Fact.out : p.Prime)
  have ht := Nat.lt_pow_self (n := t) hp.one_lt
  have hc := complement (s := t) (by omega) hu
  have ht0 : 0 < t := by
    by_contra! hz
    rw [show t=0 by omega,zero_mul] at hq
    omega
  have hP := pow_pos hp.pos s
  rw [small_digits hj] at hbin
  have hsub := bin_le hbin
  have hr := Nat.mod_lt q hP
  have hsub' : q%p^s-j < p^s := by omega
  have hde : q%p^s + q/p^s*p^s = q := by rw [mul_comm (q/_),Nat.mod_add_div]
  have hw : q-j = (q%p^s-j)+(q/p^s)*p^s := by omega
  have he : p^(t+s)-t*p^s+q = q%p^s+(p^t-t+q/p^s)*p^s := by
    rw [pow_add,← Nat.sub_mul,add_mul]
    omega
  rw [hw,he,digits s,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hsub',
    Nat.add_mul_div_right _ _ hP,Nat.div_eq_of_lt hr,zero_add,
    Nat.add_mul_div_right _ _ hP,Nat.div_eq_of_lt hsub',zero_add,
    Nat.choose_symm hsub]
  rw [show p^t-1-(t-1)=p^t-t by omega] at hc
  exact ⟨hbin,hc⟩

end ABCHeight.WittArc.Scalar
