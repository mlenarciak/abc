import WittPentCorrection

/-! # The first cost of the correction, including the fine term -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open Finset
variable {k : Type*} [Field k] {p u v n q y h : ℕ} {Y Q L H J : MP k}

lemma full_left_cost (hY : Cost p y Y) (hQ : Cost p q Q)
    (hL : Cost p (y+3*q) L) (hH : Cost p h H)
    (hbudget : h+(y+3*q)*u ≤ n+q*p) :
    Cost p n (H * ∑ j ∈ range (cut p u),
      L^j*Y^(u-j)*Q^(3*(u-j)-p)*(u.choose j : MP k)) := by
  rw [mul_sum]
  apply Cost.sum
  intro j hj
  refine (hH.mul ((((hL.pow j).mul (hY.pow _)).mul (hQ.pow _)).mul (Cost.cast _ _))).mono ?_
  have hu := (mem_range.mp hj).le.trans (Nat.sub_le ..)
  have hc := digit_cost (mem_range.mp hj)
  have ha := congrArg (q * ·) (Nat.sub_add_cancel hc)
  have hb := congrArg ((y+3*q) * ·) (Nat.sub_add_cancel hu)
  nlinarith only [ha,hb,hbudget]

lemma correction_left [Fact p.Prime] (hu : cDigit p ≤ u) (hv : v < p)
    (hY : Cost p y Y) (hQ : Cost p q Q) (hL : Cost p (y+3*q) L) (hH : Cost p h H)
    (hJ0 : fine p v = 0 → J = 0)
    (hJ : 0 < fine p v → q ≤ h ∧ Cost p (h-q+v) J)
    (hbudget : h+(y+3*q)*u ≤ n+q*p) :
    Cost p (n+v) (correction p u Y Q L H J) := by
  apply Cost.add ((full_left_cost hY hQ hL hH hbudget).mono (Nat.le_add_right ..))
  by_cases hw : 0 < fine p v
  · obtain ⟨hl,hg⟩ := hJ hw
    refine ((((hL.pow _).mul (hY.pow _)).mul hg).mul (Cost.cast _ _)).mono ?_
    have he : u-cut p u = cDigit p := by unfold cut; omega
    rw [he]
    have hf := congrArg (q * ·) (fine_shape hv hw).1
    have hc := congrArg ((y+3*q) * ·) (Nat.sub_add_cancel hu)
    have ht := Nat.sub_add_cancel hl
    unfold cut
    nlinarith only [hf,hc,ht,hbudget]
  · rw [hJ0 (by omega),mul_zero,zero_mul]
    exact Cost.zero _ _

end ABCHeight.WittArc.Pent
