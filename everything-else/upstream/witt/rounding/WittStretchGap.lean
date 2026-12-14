import WittStretchPivot

/-! # The multiplied face gap holds for every sufficiently large separation -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial Filter

theorem stretchGap_eventually {k : Type*} [Field k] [Infinite k] {p : ℕ}
    [Fact p.Prime] [CharP k p] (h : ℕ) (Q : MP k) (z : Exp) :
    ∀ᶠ N in atTop, StretchGapAt k p h Q z N := by
  filter_upwards [stretchSize_eventually k p h] with N hN
  intro n m i x y d F _ hi hD u hu b hb
  have hle : b ≤ tailWt p d := Nat.choose_ne_zero_iff.mp
    (fun he => hb (he.symm ▸ dvd_zero p))
  have ht := (F.lead.endFace_data hu).2.1
  have he := (endFace_mem.mp hu).1.2.trans hD
  have hu' := (F.lead.face_index hu).1
  have hb' : ¬ p ∣ (tailWt p u.2).choose b := by rwa [ht]
  obtain ⟨hl,P,R,hR⟩ := (F.lead.singleton hu).stretch_pivot hN F.fits hb'
  obtain ⟨e,_,hwe,hse⟩ := plane_support hR
  have hU : u.1 = p^h*z h+p*(tailWt p d-b)+p*(x+deltaFace d u+b) := by
    rw [hu',hi,Nat.mul_sub]
    have hn := Nat.mul_le_mul_left p hle
    rw [mul_add p (x+_),mul_add p x]
    omega
  rw [ht,hU] at hwe
  refine ⟨e,?_,?_⟩
  · omega
  · rw [he,ht,hU] at hse hl
    rw [mul_add (h+1) (_+_),mul_add (h+1) (p^h*_)] at hse hl
    omega

end ABCHeight.WittArc
