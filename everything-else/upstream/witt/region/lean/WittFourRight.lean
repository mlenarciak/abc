import WittFourBudget

/-! # Bounding the inverse expression after clearing a zeroth-coordinate power -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
variable {p u : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

lemma four_cleared_bound (hu : u ≤ p) {A B D : MP k}
    (hA : SlotBound p 1 A) (hB : SlotBound p (2*p) B)
    (hY : SlotBound p p (B-A^(2*p))) (hD : SlotBound p (2*p^2) (D-A^(3*p^2))) :
    SlotBound p (p^2+p*(3*p-fourSave p u)) (A^(p^2)*fourPoly p u A B D) := by
  rw [fourPoly_cleared hu, Finset.mul_sum]
  have hs := fourSave_le hu
  have he := congrArg (fun t => p*t)
    (Nat.sub_add_cancel (by omega : fourSave p u ≤ 3*p))
  apply SlotBound.add ((four_leading hA hB hY hD).mono (by
    nlinarith only [he,Nat.mul_le_mul_left p hs]))
  apply SlotBound.sum
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hl)
  have hc : fourCut p u ≤ j := le_of_not_gt (fun h => hr (mem_range.mpr h))
  by_cases hz : (u.choose j : k) = 0
  · have hz' : (u.choose j : MP k) = 0 := by rw [← map_natCast C,hz,map_zero]
    rw [hz',mul_zero,mul_zero]
    exact SlotBound.zero p _
  have ht := fourTail_degree hc hz
  have hv := congrArg (fun t => 2*p*t) (Nat.sub_add_cancel hj')
  have hw := congrArg (fun t => 2*p*t) (Nat.sub_add_cancel (by omega : u ≤ 2*p))
  apply SlotBound.binomial_term hB hY (hA.pow (2*p))
  nlinarith only [hv,hw,he,Nat.mul_le_mul_left p ht]

variable [Infinite k]

lemma four_right (hu : u ≤ p) :
    SlotBound p (p*(3*p-fourSave p u))
      (fourPoly p u (oppCoord p 0) (oppCoord p 1) (oppCoord p 2) : MP k) := by
  have hA := oppCoord_bound (k := k) (p := p) (by decide : 0 < 3)
  have hB := oppCoord_bound (k := k) (p := p) (by decide : 1 < 3)
  have hY := oppCoord_gap (k := k) (p := p) (by decide : 1 < 3)
  have hD := oppCoord_gap (k := k) (p := p) (by decide : 2 < 3)
  rw [pow_one,one_mul] at hY
  rw [pow_one] at hB
  simp only [pow_zero,zero_add,mul_one] at hA
  have H := four_cleared_bound hu hA hB hY hD
  rw [oppCoord_zero] at H ⊢
  exact H.cancel_zero le_rfl

end ABCHeight.WittArc
