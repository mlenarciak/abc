import WittLucasFace
import WittFirstStair
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # A necessary condition for every surviving digit pattern -/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

lemma binomial_split {p a b j : ℕ} (hj : ¬ p ∣ (a+b).choose j) :
    ∃ t β, t+β=j ∧ ¬ p ∣ a.choose t ∧ ¬ p ∣ b.choose β := by
  by_contra! h
  apply hj
  rw [Nat.add_choose_eq]
  apply Finset.dvd_sum
  intro u hu
  by_cases ht : p ∣ a.choose u.1
  · exact dvd_mul_of_dvd_left ht _
  exact dvd_mul_of_dvd_right (h u.1 u.2 (Finset.mem_antidiagonal.mp hu) ht) _

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i x y a b D : ℕ} {Q : MP k} {z d : Exp}

lemma Flag.lucas_shift (F : Flag p h n m Q z N i d) (hh : 0 < h)
    (gap : StretchGapAt k p h Q z N)
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hD : Index p i d = (h+1)*(p^h*z h)+p*y)
    (hn : n = i+p*a) (hm : m = i+p*b) (hab : d 0+D = a+b)
    {j : ℕ} (hj : ¬ p ∣ (a+tailWt p d).choose j)
    (hsmall : lowerCapacity p h (p*(x+j)) < p^h+p*y) :
    x ≤ y ∧ j+2*x ≤ x+y+D := by
  let S := endFace p N (residueIndex p Q z) (chart p h Q) i d
  have hp := (Fact.out : p.Prime)
  obtain ⟨t,β,ht,hb,hβ⟩ := binomial_split hj
  have short (u : EndTerm) (hu : u ∈ S) (hs : deltaFace d u ≤ t) :
      x+deltaFace d u+β ≤ y := by
    obtain ⟨v,hv,hw⟩ := gap F hh hi hD u hu β hβ
    by_contra! hlt
    have hc := first_stair (D := (h+1)*(p^h*z h)+p*y) hv
      (by rw [mul_add]; omega) (by omega)
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt hp.pos) _)
    rw [Nat.add_sub_cancel_left] at hc
    exact hsmall.not_ge (hc.trans (lowerCapacity_mono _ _ (Nat.mul_le_mul_left _ (by omega))))
  have h0 : (⟨i,d⟩ : EndTerm) ∈ S := endFace_mem.mpr ⟨⟨F.lead.1,rfl⟩,rfl⟩
  have hy : x+β ≤ y := by
    have hu := short _ h0
    simp only [deltaFace,Nat.sub_self,add_zero] at hu
    exact hu (Nat.zero_le _)
  refine ⟨by omega,?_⟩
  have hdeg := F.lead.endPoly_upper F.other F.endSize
  rw [hm] at hdeg
  suffices t ≤ y-(x+β)+D by omega
  refine F.lead.lucas_gap hdeg hab ?_ hb ?_
  · intro u hu
    have hle := F.small u.1 (endFace_mem.mp hu).1.1.1
    rw [(F.lead.face_index hu).1,hn] at hle
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle) hp.pos
  · intro u hu hs
    have := short u hu hs
    omega

end ABCHeight.WittArc
