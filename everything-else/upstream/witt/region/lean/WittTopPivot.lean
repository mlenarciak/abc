import WittTopShear

/-! # A pure highest monomial kills the shift below the capacity cutoff -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial Finset
variable {k : Type*} [Field k] {p b h n m i N x : ℕ} {P Q : MP k}
    {d z e : Exp}

lemma below_at_top (p : ℕ) (hf : Fits (h+1) e) :
    wt p e = belowWt p h e + p^h * e h := by
  have he : p^h*e h = ∑ i ∈ e.support, if i=h then p^i*e i else 0 := by
    rw [sum_ite_eq']
    split
    · rfl
    · next hn => rw [Finsupp.notMem_support_iff.mp hn,mul_zero]
  rw [wt,Finsupp.sum,belowWt,he,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have hlt := hf t ht
  by_cases hk : t=h
  · subst t
    rw [ite_eq_left rfl,ite_eq_right (lt_irrefl _),zero_add]
  · rw [ite_eq_left (show t<h by omega),ite_eq_right hk,add_zero]

lemma force_top {r D : ℕ} (hf : Fits (h+1) e)
    (hw : wt p e = p^h*b+r)
    (hs : stairWt p h e + D = (h+1)*(p^h*b+r))
    (hl : (h+1)*(p^h*b) ≤ D) (hc : lowerCapacity p h r < p^h) :
    b ≤ e h := by
  have hb := below_at_top p hf
  have hu := lowerCapacity_stair hw
  rw [mul_add,add_mul h 1 r,one_mul] at hs
  by_contra! hlt
  have hh := Nat.mul_le_mul_left (p^h) hlt
  rw [Nat.mul_succ] at hh
  omega

variable [Fact p.Prime] [CharP k p] [Infinite k]

lemma force_index (F : Flag p h n m Q z N i d)
    (hq : Pure h (z h) Q) (hb : 0 < z h)
    (hi : i = p^h*z h+p*tailWt p d+p*x)
    (hc : lowerCapacity p h (p*x) < p^h) :
    i = p^h*z h := by
  obtain ⟨hl,R,hR⟩ := F.lead.pivot F.tailSize F.fits
  obtain ⟨e,he,hwt,hst⟩ := plane_support hR
  have hf : ∀ t ∈ (layer p Q i).support, Fits (h+1) t :=
    fun t ht => F.fits _ ((mem_layer ..).mp ht).1
  have hw : wt p e = p^h*z h + p*x := by omega
  have hs : stairWt p h e + Index p i d = (h+1)*(p^h*z h+p*x) := by
    have hu : i = p^h*z h+p*x+p*tailWt p d := by omega
    have hw := congrArg (fun t => (h+1)*t) hu
    rw [mul_add (h+1) (_+_)] at hw
    omega
  have ht := force_top (plain_fits _ h R _ he) hw hs F.lower hc
  by_contra hbad
  have hw' : ∀ t ∈ (layer p Q i).support, t h ≤ z h-1 := by
    intro t hT
    obtain ⟨hQ,hwt⟩ := (mem_layer ..).mp hT
    by_contra! hg
    apply hbad
    rw [← hwt,hq.2 _ hQ (by omega),slot_weight]
  have := plain_le hf hw' R _ he
  omega

end ABCHeight.WittArc.TopTerm
