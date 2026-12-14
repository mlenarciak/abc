import WittScalarChart

/-!
# Scalar separation with a nonvanishing leading digit

The usual capacity condition characterizes both degree budgets if the high
binomial survives. This includes every budget at a target c times a power of
the characteristic, with c a nonzero digit.
-/

namespace ABCHeight.WittArc.Scalar
open Spine
variable {k : Type*} [Field k] [Infinite k] {p h j q v t a c x : ℕ}
    [Fact p.Prime] [CharP k p]

lemma below (ht : t ≤ h+1) (hc : lowerCapacity p (h+1) j < t*p^h) :
    j < p^h := by
  by_contra! hbad
  have hh := lowerCapacity_mono p (h+1) hbad
  rw [capacity_pow (Nat.lt_succ_self h)] at hh
  exact hc.not_ge ((Nat.mul_le_mul_right _ ht).trans hh)

lemma covered (ht : t ≤ h+1) (hD : t*p^h ≤ q) : Pays p h t q v := by
  intro j hj hc
  rw [small_digits (below ht hc)] at hj
  have hlow := bin_le hj
  have hp := (Fact.out : p.Prime)
  have hq : t ≤ q/p^h := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr hD
  have hB := Nat.mul_le_mul_left (p^h) hq
  rw [mul_comm _ t] at hB
  have := Nat.mod_add_div q (p^h)
  omega

lemma forward (ht : t ≤ h+1) (hs : Span k p (h+1) (t*p^h) q v 0 0)
    (hu : q < t*p^h → ¬ p ∣ (t-1).choose (q/p^h)) : Pays p h t q v := by
  by_cases hq : q < t*p^h
  · obtain ⟨A,B,hA,hB,he⟩ := hs
    have hp := (Fact.out : p.Prime)
    intro j hj hc
    have hr : t*p^h ≤ p^(t+h) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le
    exact universal hA.box hB.box he hq hc (bin_le hj) hr
      (padded hq (hu hq) (below ht hc) hj)
  exact covered ht (not_lt.mp hq)

theorem span_iff (hl : 0 < t) (ht : t ≤ h+1)
    (hu : q < t*p^h → ¬ p ∣ (t-1).choose (q/p^h)) :
    Span k p (h+1) (t*p^h) q v 0 0 ↔ Pays p h t q v :=
  ⟨fun hs => forward ht hs hu,span_of_pays hl ht⟩

lemma automatic (hc : 0 < c) (hc' : c < p) (hx : x < c*p^a) :
    ¬ p ∣ (c*p^a-1).choose x := by
  have hp := (Fact.out : p.Prime)
  have hP := pow_pos hp.pos a
  have hu : x/p^a < c := (Nat.div_lt_iff_lt_mul hP).mpr hx
  have hr := Nat.mod_lt x hP
  have he : c*p^a-1 = (p^a-1)+(c-1)*p^a := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right (p^a) (show 1 ≤ c from hc)
    rw [one_mul] at this
    omega
  rw [he,digits a,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : p^a-1<p^a),
    Nat.add_mul_div_right _ _ hP,Nat.div_eq_of_lt (by omega : p^a-1<p^a),zero_add,
    binomial_below_prime (by omega : c-1<p)]
  have hb := complement hr (a := x%p^a) (by rw [Nat.choose_self]; exact hp.not_dvd_one)
  rw [show p^a-1-x%p^a+x%p^a=p^a-1 by omega] at hb
  exact ⟨hb,by omega⟩

theorem span_iff_of_power (hc : 0 < c) (hc' : c < p) (ht : c*p^a ≤ h+1) :
    Span k p (h+1) (c*p^a*p^h) q v 0 0 ↔ Pays p h (c*p^a) q v := by
  have hp := (Fact.out : p.Prime)
  refine span_iff (Nat.mul_pos hc (pow_pos hp.pos _)) ht ?_
  intro hq
  exact automatic hc hc' ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr hq)

end ABCHeight.WittArc.Scalar
