import WittExchangeDown

/-! # Exact collision criterion through the last elementary exchange -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Exchange

open Finset
variable {k : Type*} [Field k] {p h : ℕ} {a e : Exp} {Q R : MP k}

lemma visible_of_clear (H : ¬ Collision p a) (B : Bound a Q)
    (hz : a ∈ Q.support) : Visible p Q a := by
  unfold Visible
  rw [sum_eq_single_of_mem a (mem_filter.mpr ⟨hz,rfl,rfl⟩)]
  · exact MvPolynomial.mem_support_iff.mp hz
  · intro e he he'
    obtain ⟨he,hw,hA⟩ := mem_filter.mp he
    exact (H ⟨e,lt_of_le_of_ne (B e he) (toColex.injective.ne he'),hw.le,hA⟩).elim

/-- A competitor with higher energy that fits under the same joint degree. -/
def Rival (p : ℕ) (a : Exp) : Prop :=
  ∃ (e : Exp) (t : ℕ), toColex e < toColex a ∧
    energy p e = energy p a+p^2*t ∧ wt p e+p^2*t ≤ wt p a

lemma rival_iff (hp : 1 < p) (ha : Fits (h+1) a)
    (hh : 2 ≤ h) (hc : p^(h-3) ≤ 4) : Rival p a ↔ Collision p a := by
  constructor
  · rintro ⟨e,_,hl,hA,hw⟩
    exact descend hp hh hc ha hl hA hw
  · rintro ⟨e,hl,hw,hA⟩
    exact ⟨e,0,hl,by simpa using hA,by simpa using hw⟩

variable [Infinite k] [Fact p.Prime] [CharP k p]

theorem universal_of_no_rival (h : ℕ) (H : ¬ Rival p a) : Universal k p (h+1) a := by
  have hh : ¬ Collision p a := by
    rintro ⟨e,hl,hw,hA⟩
    exact H ⟨e,0,hl,by simpa using hA,by simpa using hw⟩
  intro Q R n m hQ hR he B hz
  have hQ' : ∀ t ∈ Q.support, Fits (h+1) t := fun _ ht => (hQ _ ht).1
  have hR' : ∀ t ∈ R.support, Fits (h+1) t := fun _ ht => (hR _ ht).1
  have ht := leading_preserved he hQ' hR' B hz
  refine ⟨(hQ _ hz).2,(hR _ ht).2,?_⟩
  obtain ⟨e,hl,hA,hc,_,_,_,hs⟩ := Fine.witness_mod_sq (n:=n) (m:=m)
    hQ' (fun _ hw => (hQ _ hw).2) (fun _ hw => (hR _ hw).2)
    he B hz (visible_of_clear hh B hz)
  by_contra! hbad
  have hne : e ≠ a := by
    rintro rfl
    omega
  obtain ⟨t,het⟩ := Fine.sq_gap hA hc
  exact H ⟨e,t,lt_of_le_of_ne hl (toColex.injective.ne hne),het,by omega⟩

theorem universal_iff_no_collision (ha : Fits (h+1) a) (hc : p^(h-3) ≤ 4) :
    Universal k p (h+1) a ↔ ¬ Collision p a := by
  refine ⟨fun HU H => not_universal_of_collision ha H HU,fun H => ?_⟩
  by_cases hh : 2 ≤ h
  · exact universal_of_no_rival h
      (fun hr => H ((rival_iff (Fact.out : p.Prime).one_lt ha hh hc).mp hr))
  apply universal_of_cuts
  apply cuts_of_subcritical ha
  intro i hi
  rw [show i=0 by omega]
  simp [belowWt,(Fact.out : p.Prime).pos]

theorem five_iff (ha : Fits 5 a) (hp : p ≤ 3) :
    Universal k p 5 a ↔ ¬ Collision p a :=
  universal_iff_no_collision (h:=4) ha (by simpa using hp.trans (by decide : 3 ≤ 4))

theorem six_iff (ha : Fits 6 a) (hp : p = 2) :
    Universal k p 6 a ↔ ¬ Collision p a :=
  universal_iff_no_collision (h:=5) ha (by rw [hp];decide)

end ABCHeight.InverseWitt.Mixed.Exchange

#print axioms ABCHeight.InverseWitt.Mixed.Exchange.leading_preserved
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.trade
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.descend
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.rival_iff
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.universal_of_no_rival
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.universal_iff_no_collision
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.five_iff
#print axioms ABCHeight.InverseWitt.Mixed.Exchange.six_iff
