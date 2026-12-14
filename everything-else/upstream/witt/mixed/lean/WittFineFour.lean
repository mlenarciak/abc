import WittFineWitness
import InverseWittMixedSharp

/-! # Exact four-slot price criterion -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Fine

open Finset
variable {p r s c b : ℕ} {a e : Exp}

def quad (r s c b : ℕ) : Exp := triple 1 b c s + Finsupp.single 0 r

lemma quad_fits (r s c b : ℕ) : Fits 4 (quad r s c b) := by
  intro i hi
  rw [quad,Finsupp.support_add_eq_union,mem_union] at hi
  rcases hi with hi|hi
  · exact triple_fits 1 b c s i hi
  · have := mem_singleton.mp (Finsupp.support_single_subset hi)
    omega

lemma eq_quad (ha : Fits 4 a) : a = quad (a 0) (a 1) (a 2) (a 3) := by
  ext i
  by_cases hi : i < 4
  · interval_cases i <;> simp [quad,triple]
  · simp [quad,triple,fits_zero ha (not_lt.mp hi),show i ≠ 0 by omega,show i ≠ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega]

lemma quad_wt (p r s c b : ℕ) :
    wt p (quad r s c b) = r+p*s+p^2*c+p^3*b := by
  simp only [quad,triple,wt_add,weight_single,pow_one,pow_zero,one_mul]
  ring

lemma quad_A (p r s c b : ℕ) :
    energy p (quad r s c b) = r+2*(p*s)+3*(p^2*c)+4*(p^3*b) := by
  simp only [quad,triple,energy_add,energy_single,pow_one,pow_zero,one_mul]
  ring

lemma four_wt (p : ℕ) (ha : Fits 4 a) :
    wt p a = a 0+p*a 1+p^2*a 2+p^3*a 3 := by
  conv_lhs => rw [eq_quad ha,quad_wt]

lemma four_A (p : ℕ) (ha : Fits 4 a) :
    energy p a = a 0+2*(p*a 1)+3*(p^2*a 2)+4*(p^3*a 3) := by
  conv_lhs => rw [eq_quad ha,quad_A]

def Test4 (p : ℕ) (a : Exp) : Prop :=
  (a 2 = 0 ∨ a 0 < p^2) ∧
  (a 3 = 0 ∨ a 0 + 2*(p*a 1) + 3*(p^2*(a 0 / p^2)) < 2*p^3)

lemma sq_gap {x y : ℕ} (h : x ≤ y) (ha : y ≡ x [MOD p^2]) :
    ∃ t, y = x+p^2*t := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h).mp ha.symm
  exact ⟨t,by omega⟩

/-- Order, first degree and the refined residue exclude all competitors. -/
theorem Test4.strict (H : Test4 p a) (hp : 0 < p) (ha : Fits 4 a)
    (hl : toColex e < toColex a) (hw : wt p e ≤ wt p a)
    (hc : energy p e ≡ energy p a [MOD p^2]) : energy p e < energy p a := by
  by_contra! hbad
  obtain ⟨t,ht⟩ := sq_gap hbad hc
  have he := fits_colex ha hl
  obtain ⟨i,hi,hlt⟩ := Finsupp.Colex.lt_iff.mp hl
  change e i < a i at hlt
  change ∀ j, i < j → e j = a j at hi
  have hi' := ha i (Finsupp.mem_support_iff.mpr (by omega))
  rw [four_A p he,four_A p ha] at ht
  rw [four_wt p he,four_wt p ha] at hw
  interval_cases i
  · rw [hi 1 (by decide),hi 2 (by decide),hi 3 (by decide)] at ht
    omega
  · rw [hi 2 (by decide),hi 3 (by decide)] at ht hw
    have := Nat.mul_lt_mul_of_pos_left hlt hp
    omega
  · rw [hi 3 (by decide)] at ht hw
    have h := Nat.mul_le_mul_left (p^2) hlt
    rw [Nat.mul_succ] at h
    obtain ⟨h0,_⟩ := H
    omega
  · obtain ⟨_,h0⟩ := H
    have h : p^2*(a 2 + 2*p*a 3 + t) ≤ a 0 + p^2*(e 2 + 2*p*e 3) := by
      rw [mul_add,mul_add,mul_add,
        show p^2*(2*p*a 3) = 2*(p^3*a 3) by ring,show p^2*(2*p*e 3) = 2*(p^3*e 3) by ring]
      omega
    have hpos := pow_pos hp 2
    have hd : a 2 + 2*p*a 3 + t ≤ a 0 / p^2 + (e 2 + 2*p*e 3) := by
      rw [← Nat.add_mul_div_left _ _ hpos]
      exact (Nat.le_div_iff_mul_le hpos).mpr (by rw [mul_comm];exact h)
    have hq := Nat.mul_le_mul_left (p^2) hd
    rw [mul_add,mul_add,mul_add,mul_add,
      show p^2*(2*p*a 3) = 2*(p^3*a 3) by ring,show p^2*(2*p*e 3) = 2*(p^3*e 3) by ring] at hq
    have hh := Nat.mul_le_mul_left (p^3) hlt
    rw [Nat.mul_succ] at hh
    omega

lemma Test4.visible {k : Type*} [Field k] {Q : MP k}
    (H : Test4 p a) (hp : 0 < p) (ha : Fits 4 a) (B : Bound a Q)
    (hz : a ∈ Q.support) : Visible p Q a := by
  unfold Visible
  rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨hz,rfl,rfl⟩)]
  · exact MvPolynomial.mem_support_iff.mp hz
  · intro e he he'
    obtain ⟨he,hw,hA⟩ := mem_filter.mp he
    have hc : energy p e ≡ energy p a [MOD p^2] := by rw [hA]
    have := H.strict hp ha (lt_of_le_of_ne (B e he) (toColex.injective.ne he')) hw.le hc
    omega

variable {k : Type*} [Field k] [Infinite k] [Fact p.Prime] [CharP k p]

theorem Test4.universal (H : Test4 p a) (ha : Fits 4 a) : Universal k p 4 a := by
  intro Q R n m hQ hR he B hz
  have hp := (Fact.out : p.Prime).pos
  have hv := H.visible hp ha B hz
  obtain ⟨e,hl,hA,hc,_,hn',hm',hs⟩ := witness_mod_sq (h:=3) (n:=n) (m:=m)
    (fun _ ht => (hQ _ ht).1) (fun _ ht => (hQ _ ht).2) (fun _ ht => (hR _ ht).2)
    he B hz hv
  have hw : wt p a ≤ wt p e := by
    by_contra! hbad
    have hne : e ≠ a := fun heq => ne_of_lt hbad (congrArg (wt p) heq)
    exact hA.not_gt (H.strict hp ha (lt_of_le_of_ne hl (toColex.injective.ne hne)) hbad.le hc)
  exact ⟨hw.trans hn',hw.trans hm',(Nat.add_le_add hw hA).trans hs⟩

end ABCHeight.InverseWitt.Mixed.Fine
