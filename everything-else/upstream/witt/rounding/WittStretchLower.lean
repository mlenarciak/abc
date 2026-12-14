import WittFlagStrip
import WittCancellation

/-! # Exact obstructing monomials at every inadmissible rounding power -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {h j : ℕ}

lemma LowerSlots.add_slot {h W i : ℕ} {e : Exp} {R : MP k}
    (H : LowerSlots p h W e R) (hi : i < h) (a : ℕ) :
    LowerSlots p h (W + (i+1)*p^i*a) (e+Finsupp.single i a)
      (R * inverseTerm p i a) := by
  refine ⟨?_,?_,H.val.mul (inverseTerm_reverses i a)⟩
  · intro j hj
    rw [Finsupp.support_add_eq_union,mem_union] at hj
    rcases hj with hj|hj
    · exact H.fits _ hj
    · have := mem_singleton.mp (Finsupp.support_single_subset hj)
      omega
  · have he : (monomial (e+Finsupp.single i a) 1 : MP k) = monomial e 1 * X i^a := by
      rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul]
    rw [he]
    intro U V hu hv huv
    rw [map_mul,map_mul,H.pair U V hu hv huv,
      inverseTerm_presents i a U V hu hv huv]

omit [CharP k p] in
lemma LowerSlots.enlarge {W : ℕ} {e : Exp} {R : MP k}
    (H : LowerSlots p j W e R) (hj : j ≤ h) :
    LowerSlots p h W e R :=
  ⟨fun i hi => (H.fits i hi).trans_le hj,H.pair,H.val⟩

lemma shortPower (t : ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ (e : Exp) (R : MP k), LowerSlots p (t+1) (t*p^(t+1)*r) e R ∧
      wt p e < p^(t+1)*r := by
  have hp := (Fact.out : p.Prime).two_le
  induction t with
  | zero =>
    refine ⟨_,_,lower_one _,?_⟩
    rw [slot_weight,zero_mul,zero_mul,mul_zero]
    exact Nat.mul_pos (pow_pos (by omega) _) hr
  | succ t ih =>
    obtain ⟨e,R,H,hcost⟩ := ih
    have H' := (H.add_slot (Nat.lt_succ_self t) ((p-2)*p*r)).extend r
    have hp2 : (p-2)+2 = p := by omega
    have he : t*p^(t+1)*r+(t+1)*p^t*((p-2)*p*r)+(t+1+1)*p^(t+1)*r =
        (t+1)*p^(t+1+1)*r := by
      rw [pow_succ p (t+1),pow_succ p t]
      have h := congrArg (fun a : ℕ => (t+1)*p^t*a*p*r) hp2
      nlinarith only [h]
    rw [he] at H'
    refine ⟨_,_,H',?_⟩
    rw [wt_add,wt_add,slot_weight,slot_weight,pow_succ p (t+1),pow_succ p t]
    rw [pow_succ p t] at hcost
    have h := congrArg (fun a : ℕ => p^t*a*p*r) hp2
    nlinarith only [h,hcost]

theorem sharp_collision (hj : j ≤ h) (hgap : p^(h-j) < j) :
    ∃ (e : Exp) (R : MP k), LowerSlots p h ((h+1)*p^h) e R ∧
      wt p e < p^h+p^j := by
  let q := p^(h-j)
  have hp := (Fact.out : p.Prime).pos
  have hq : q+1 ≤ j := hgap
  have hh : 1 ≤ h := by omega
  have hj' : p^(q+1)*p^(j-(q+1)) = p^j := by rw [← pow_add,Nat.add_sub_of_le hq]
  have hq' : q*p^j = p^h := by rw [← pow_add,Nat.sub_add_cancel hj]
  have hh' : p^(h-1)*p = p^h := by rw [← pow_succ,Nat.sub_add_cancel hh]
  obtain ⟨e,R,H,hcost⟩ := shortPower (p := p) (k := k) q (pow_pos hp (j-(q+1)))
  rw [mul_assoc,hj',hq'] at H
  rw [hj'] at hcost
  have ha := (H.enlarge (hq.trans hj)).add_slot (show h-1<h by omega) p
  rw [Nat.sub_add_cancel hh,mul_assoc,hh',add_comm,← Nat.succ_mul] at ha
  refine ⟨_,_,ha,?_⟩
  rw [wt_add,slot_weight,hh']
  omega

theorem sharp_rounding_fails [Infinite k] (hj : j ≤ h)
    (hgap : p^(h-j) < j) : FailsAt k p h j := by
  obtain ⟨e,R,H,hcost⟩ := sharp_collision (k := k) hj hgap
  have hp := pow_pos (Fact.out : p.Prime).pos (h-j)
  exact H.fails_at (by omega) hj hcost

end ABCHeight.WittArc
