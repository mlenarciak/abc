import WittFourSection

/-! # The two degree estimates for the truncated binomial -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
variable {p u j n m : ℕ} {k : Type*} [Field k]

lemma SlotBound.cast (p r : ℕ) : SlotBound p 0 (r : MP k) := by
  simpa only [map_natCast] using SlotBound.const p (r : k)

lemma SlotBound.binomial_term {A B C : MP k} (hA : SlotBound p n A)
    (hB : SlotBound p m B) (hC : SlotBound p j C) (a b c d N : ℕ)
    (he : n*a+(m*b+j*c) ≤ N) :
    SlotBound p N (A^a*(B^b*C^c*(d:MP k))) := by
  have H := (hA.pow a).mul (((hB.pow b).mul (hC.pow c)).mul (SlotBound.cast p d))
  rw [Nat.add_zero] at H
  exact H.mono he

lemma four_left (hu : u ≤ p) :
    SlotBound p (p*(p+u)) (fourPoly p u (X 0) (X 1) (X 2) : MP k) := by
  have h0 := SlotBound.var (k := k) p (by decide : 0 < 3)
  have h1 := SlotBound.var (k := k) p (by decide : 1 < 3)
  have h2 := SlotBound.var (k := k) p (by decide : 2 < 3)
  rw [pow_zero] at h0
  rw [pow_one] at h1
  have ha := h0.pow (2*p)
  rw [one_mul] at ha
  have hb := (h1.mono (by omega : p ≤ 2*p)).sub ha
  rw [fourPoly,Finset.mul_sum]
  refine (h2.mono ?_).sub (SlotBound.sum ?_)
  · rw [mul_add,sq]; omega
  intro j hj
  apply SlotBound.binomial_term h1 hb h0
  have hs := fourCut_degree (mem_range.mp hj)
  have ht := le_trans (mem_range.mp hj).le (fourCut_le p u)
  have hm := Nat.sub_add_cancel hs
  have hn := congrArg (fun t => p*t) (Nat.sub_add_cancel (by omega : u ≤ 2*p))
  have ho := congrArg (fun t => 2*p*t) (Nat.sub_add_cancel ht)
  nlinarith only [hm,hn,ho]

variable [Fact p.Prime] [CharP k p] [Infinite k]

omit [Infinite k] in
lemma fourTail_degree (hj' : fourCut p u ≤ j)
    (hc : (u.choose j : k) ≠ 0) : fourSave p u ≤ j := by
  unfold fourSave
  split
  · next he =>
    subst u
    by_contra! hlt
    have hp := (Fact.out : p.Prime).two_le
    unfold fourCut at hj'
    exact hc ((CharP.cast_eq_zero_iff k p _).mpr
      ((Fact.out : p.Prime).dvd_choose_self (by omega) hlt))
  · exact hj'


omit [Fact p.Prime] in
lemma fourSave_le (hu : u ≤ p) : fourSave p u ≤ p := by
  unfold fourSave
  split
  · exact le_rfl
  · exact (fourCut_le p u).trans hu

omit [Infinite k] in
lemma four_leading {A B D : MP k}
    (hA : SlotBound p 1 A) (hB : SlotBound p (2*p) B)
    (hY : SlotBound p p (B-A^(2*p))) (hD : SlotBound p (2*p^2) (D-A^(3*p^2))) :
    SlotBound p (3*p^2) (A^(p^2)*D-B^(2*p)) := by
  have hc : SlotBound p (2*p^2) (B^p+(A^(2*p))^p) := by
    refine ((hB.pow p).mono ?_).add (((hA.pow (2*p)).pow p).mono ?_)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
  have he : A^(p^2)*D-B^(2*p) =
      A^(p^2)*(D-A^(3*p^2))-(B-A^(2*p))^p * (B^p+(A^(2*p))^p) := by
    rw [sub_pow_char]
    rw [← pow_mul A,mul_assoc 2 p p,← sq p,mul_comm 2 p,pow_mul B]
    have hf : 3*p^2 = 2*p^2 + p^2 := by omega
    rw [hf,pow_add,show 2*p^2=p^2*2 by omega,pow_mul A (p^2)]
    ring
  rw [he]
  refine (((hA.pow (p^2)).mul hD).mono ?_).sub (((hY.pow p).mul hc).mono ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

end ABCHeight.WittArc
