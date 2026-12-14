import WittExchangeInverse

/-! # Exact energy decrements for small slots -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Exchange

variable {p h j : ℕ} {a e : Exp}

lemma lt_single (hd : Fits j e) : toColex e < toColex (Finsupp.single j 1) := by
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨j,?_,?_⟩
  · intro i hi
    change e i = Finsupp.single j 1 i
    rw [fits_zero hd hi.le,Finsupp.single_eq_of_ne hi.ne']
  · change e j < Finsupp.single j 1 j
    rw [fits_zero hd le_rfl,Finsupp.single_eq_same]
    exact Nat.one_pos

lemma fits_single (j r : ℕ) (hj : j < h) : Fits h (Finsupp.single j r) := by
  intro i hi
  rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]

lemma fits_sum (ha : Fits h a) (he : Fits h e) : Fits h (a+e) := by
  intro i hi
  rw [Finsupp.support_add_eq_union,Finset.mem_union] at hi
  exact hi.elim (ha i) (he i)

lemma supplement (hp : 1 < p) (h : p^j ≤ 4) :
    ∃ d : Exp, Fits (j+2) d ∧ energy p d+p^2=p^(j+2) ∧ wt p d ≤ p^2 := by
  have he : p^(j+2) = p^j*p^2 := pow_add ..
  have hpos : 0 < p^j := pow_pos (by omega) _
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hpos.ne') with hq|hq
  · refine ⟨0,fun _ hi => ?_,?_,?_⟩
    · simp at hi
    · rw [he,← hq,one_mul]
      simp [energy]
    · simp [wt]
  rcases (show p^j=2 ∨ p^j=3 ∨ p^j=4 by omega) with ht|ht|ht
  · refine ⟨Finsupp.single 0 (p^2),fits_single _ _ (by omega),?_,?_⟩
    · rw [energy_single,he,ht]
      ring
    · rw [weight_single,pow_zero,one_mul]
  · refine ⟨Finsupp.single 1 p,fits_single _ _ (by omega),?_,?_⟩
    · rw [energy_single,he,ht]
      ring
    · rw [weight_single,pow_one,pow_two]
  · have hj : 0 < j := by
      by_contra! hle
      rw [show j=0 by omega,pow_zero] at ht
      omega
    refine ⟨Finsupp.single 2 1,fits_single _ _ (by omega),?_,?_⟩
    · rw [energy_single,he,ht]
      ring
    · rw [weight_single,mul_one]

lemma trade (hp : 1 < p) (h : p^j ≤ 4) :
    ∃ d : Exp, toColex d < toColex (Finsupp.single (j+2) 1) ∧
      energy p d + p^2 = (j+2+1)*p^(j+2) ∧ wt p d ≤ p^(j+2)+p^2 := by
  obtain ⟨d,hf,ha,hw⟩ := supplement hp h
  refine ⟨Finsupp.single (j+1) p + d,
    lt_single (fits_sum (fits_single _ _ (by omega)) hf),?_,?_⟩
  · rw [energy_add,energy_single,add_assoc,ha,← pow_succ]
    ring
  · rw [wt_add,weight_single,← pow_succ]
    exact Nat.add_le_add_left hw _

lemma drop_middle (hp : 1 < p) (h : p^j ≤ 4) (hm : e (j+2) ≠ 0) :
    ∃ f : Exp, toColex f < toColex e ∧
      energy p f+p^2=energy p e ∧ wt p f ≤ wt p e+p^2 := by
  obtain ⟨d,hd,ha,hw⟩ := trade hp h
  have hl : Finsupp.single (j+2) 1 ≤ e := Finsupp.single_le_iff.mpr (by omega)
  let r := e - Finsupp.single (j+2) 1
  have he : e = Finsupp.single (j+2) 1 + r := (add_tsub_cancel_of_le hl).symm
  refine ⟨d+r,?_,?_,?_⟩
  · conv_rhs => rw [he]
    exact add_lt_add_left hd (toColex r)
  · conv_rhs => rw [he,energy_add,energy_single,mul_one]
    rw [energy_add]
    omega
  · conv_rhs => rw [he,wt_add,weight_single,mul_one]
    rw [wt_add]
    omega

lemma bottom_exchange {u v : ℕ} (hp : 1 < p) (hg : p^2 ≤ u+2*(p*v)) :
    ∃ u' v', (v'<v ∨ v'=v ∧ u'<u) ∧
      u'+2*(p*v')+p^2=u+2*(p*v) ∧ u'+p*v' ≤ u+p*v := by
  by_cases hu : p^2 ≤ u
  · have hpos : 0 < p^2 := pow_pos (by omega) _
    exact ⟨u-p^2,v,Or.inr ⟨rfl,by omega⟩,by omega,by omega⟩
  let t := u+2*(p*v)-p^2
  have hv := Nat.mod_add_div t (2*p)
  have hl : t < 2*p*v := by unfold t; rw [mul_assoc]; omega
  have hv' : t/(2*p) < v := Nat.div_lt_of_lt_mul hl
  have hw := Nat.mod_lt t (by omega : 0 < 2*p)
  have ht : t+p^2 = u+2*(p*v) := Nat.sub_add_cancel hg
  have hm := Nat.mul_le_mul_right p hp
  rw [show Nat.succ 1 = 2 by rfl,← pow_two] at hm
  rw [mul_assoc] at hv
  exact ⟨t%(2*p),t/(2*p),Or.inl hv',by omega,by omega⟩

end ABCHeight.InverseWitt.Mixed.Exchange
