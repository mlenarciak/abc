import WittPentError

/-! # The second cost after multiplying by Q^p -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open Finset
variable {k : Type*} [Field k] {p u v n q y h : ℕ} {Y Q L H J B : MP k}

lemma full_right_cost (hv : v < p)
    (hY : Cost p y Y) (hQ : Cost p q Q) (hL : Cost p (5*p) L) (hH : Cost p h H)
    (hc : y+3*q=6*p) (hh : h+6*p*u=n)
    (hw : fine p v ≤ h)
    (hE : Cost p (q*(3*(u-cut p u))+h-fine p v) (Q^(3*(u-cut p u))*H-Q^p*J)) :
    Cost p (n-gain p u v) (H*(L+Y*Q^3)^u-Q^p*correction p u Y Q L H J) := by
  rw [correction_cleared]
  have h0 : gain p u v ≤ n := by
    have := Nat.mul_le_mul_left p (show cut p u ≤ u from Nat.sub_le ..)
    unfold gain
    nlinarith only [this,hh,hw,Nat.zero_le (p*u)]
  have hn := Nat.sub_add_cancel h0
  unfold gain at hn ⊢
  apply Cost.add
  · refine ((((hL.pow _).mul (hY.pow _)).mul hE).mul (Cost.cast _ _)).mono ?_
    have ht := Nat.sub_add_cancel (hw.trans (Nat.le_add_left _ (q*(3*(u-cut p u)))))
    have ha := congrArg (· * (u-cut p u)) hc
    have hb := congrArg (6*p * ·)
      (Nat.sub_add_cancel (by unfold cut; omega : cut p u ≤ u))
    nlinarith only [ht,ha,hb,hn,hh]
  · rw [mul_sum]
    apply Cost.sum
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp hj
    have hj0 := Nat.le_of_lt_succ (mem_range.mp hl)
    have hj1 : cut p u + 1 ≤ j := le_of_not_gt (fun h => hr (mem_range.mpr h))
    have hj2 := Nat.mul_le_mul_left p hj1
    rw [Nat.mul_succ] at hj2
    have hw' := (fine_le p v).trans hv.le
    have ha := congrArg (· * (u-j)) hc
    have hb := congrArg (6*p * ·) (Nat.sub_add_cancel hj0)
    refine (hH.mul ((((hL.pow j).mul (hY.pow _)).mul (hQ.pow _)).mul (Cost.cast _ _))).mono ?_
    nlinarith only [ha,hb,hn,hh,hj2,hw']

lemma correction_right [Fact p.Prime] (hu' : cDigit p ≤ u) (hu : u < p) (hv : v < p)
    (hY : Cost p y Y) (hQ : Cost p q Q) (hL : Cost p (5*p) L) (hH : Cost p h H)
    (hc : y+3*q=6*p) (hh : h+6*p*u=n)
    (hJ0 : fine p v = 0 → J = 0)
    (hJ : 0 < fine p v → fine p v ≤ h ∧ Cost p (h-fine p v) (H-Q*J))
    (hB : Cost p (n-p^2) (Q^p*B-H*(L+Y*Q^3)^u)) :
    Cost p (n-gain p u v) (Q^p*(B-correction p u Y Q L H J)) := by
  obtain ⟨hw,he⟩ := error_position hu' hv hQ hH hJ0 hJ
  rw [mul_sub,← sub_add_sub_cancel _ (H*(L+Y*Q^3)^u)]
  exact (hB.mono (Nat.sub_le_sub_left (gain_le hu hv).le _)).add
    (full_right_cost hv hY hQ hL hH hc hh hw he)

end ABCHeight.WittArc.Pent
