import InverseWittTranslation

noncomputable section

section
/-! # The plane substitution cannot introduce degree in the highest slot -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial Finset Mesh WittVector
variable {k : Type*} [Field k] {p b h n m : ℕ} {P Q : MP k}
    [Fact p.Prime] [Infinite k]

omit [Infinite k] in
lemma flagSlots_point (p h : ℕ) [Fact p.Prime] :
    flagSlots p h k = point p (h+1) k := by
  ext1 i
  rw [flagSlots,WittVector.sum_coeff_eq_coeff_sum,point,coeff_init,coeff_mk]
  · simp only [singleSlot,coeff_mk]
    simp only [sum_ite_eq,mem_range]
  · intro j
    refine ⟨fun a b => Subtype.ext ?_⟩
    have H (t : ℕ) (ht : (singleSlot p t (X t : MP k)).coeff j ≠ 0) : j = t := by
      by_contra hn
      exact ht (ite_eq_right hn)
    exact (H _ a.property.2).symm.trans (H _ b.property.2)

omit [Infinite k] in
lemma plain_eval (hP : ∀ e ∈ P.support, Fits (h+1) e) (R Z : WittVector p k) :
    eval Z.coeff (translated h P R) = eval (Z+R).coeff P := by
  rw [translated_eval,flagSlots_point,read_point]
  apply eval_same hP
  intro i hi
  have he : truncate (h+1) (init (h+1) Z+R) = truncate (h+1) (Z+R) := by
    rw [map_add,truncate_init,map_add]
  exact congrArg (fun U : TruncatedWittVector p (h+1) k => U.coeff ⟨i,hi⟩) he

lemma plain_fits (P : MP k) (h : ℕ) (R : WittVector p k) :
    ∀ e ∈ (translated h P R).support, Fits (h+1) e := by
  have he : trim (h+1) (translated h P R) = translated h P R := by
    apply MvPolynomial.funext
    intro v
    rw [eval_trim,translated_eval,translated_eval,flagSlots_point]
    have hh := (point_small (p := p) (L := h+1) (k := k)).cut_eq v
    unfold readAt cut at hh
    rw [hh]
  rw [← he]
  exact fun _ hw => mem_trim _ _ hw

lemma plain_axis (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (R : WittVector p k) (v : ℕ → k) :
    axis h (translated h P R) v =
      Polynomial.taylor (((WittVector.mk p v)+R).coeff h - v h)
        (axis h P ((WittVector.mk p v)+R).coeff) := by
  apply Polynomial.funext
  intro t
  rw [axis_eval,Polynomial.taylor_apply,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,axis_eval]
  change eval (WittVector.mk p (update v h t)).coeff _ = _
  rw [plain_eval hP]
  apply eval_same hP
  intro i hi
  have hl (j : ℕ) (hj : j < i) :
      (WittVector.mk p (update v h t)).coeff j = (WittVector.mk p v).coeff j :=
    ite_eq_right (by omega : j ≠ h)
  have he := add_coeff_diff _ _ R i hl
  rw [coeff_mk,coeff_mk,update] at he
  rw [sub_eq_iff_eq_add.mp he,update]
  by_cases hh : i=h
  · simp only [hh,ite_true]; ring
  · simp [hh]

lemma plain_le (hP : ∀ e ∈ P.support, Fits (h+1) e)
    (hw : ∀ e ∈ P.support, e h ≤ b) (R : WittVector p k) :
    ∀ e ∈ (translated h P R).support, e h ≤ b := by
  apply axis_forces_le
  intro v
  rw [plain_axis hP,Polynomial.natDegree_taylor]
  exact axis_bound hw _

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # A pure highest monomial kills the shift below the capacity cutoff -/

namespace ABCHeight.InverseWitt.TopTerm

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

lemma force_index (F : Flag p h n m Q z N i d) {u : EndTerm}
    (hu : u ∈ endFace p N (residueIndex p Q z) (chart p h Q) i d)
    (hq : Pure h (z h) Q) (hb : 0 < z h)
    (hi : u.1 = p^h*z h+p*tailWt p u.2+p*x)
    (hc : lowerCapacity p h (p*x) < p^h) :
    u.1 = p^h*z h := by
  have ht : tailSize p {u.1} (chart p h Q) N := by
    intro w hw
    rw [mem_singleton.mp hw]
    exact F.tailSize _ (endFace_mem.mp hu).1.1.1
  obtain ⟨hl,R,hR⟩ := (F.lead.singleton hu).pivot ht F.fits
  have hlower := F.lower.trans_eq (endFace_mem.mp hu).1.2.symm
  obtain ⟨e,he,hwt,hst⟩ := plane_support hR
  have hf : ∀ t ∈ (layer p Q u.1).support, Fits (h+1) t :=
    fun t ht => F.fits _ ((mem_layer ..).mp ht).1
  have hw : wt p e = p^h*z h + p*x := by omega
  have hs : stairWt p h e + Index p u.1 u.2 = (h+1)*(p^h*z h+p*x) := by
    have hu : u.1 = p^h*z h+p*x+p*tailWt p u.2 := by omega
    have hw := congrArg (fun t => (h+1)*t) hu
    rw [mul_add (h+1) (_+_)] at hw
    omega
  have ht := force_top (plain_fits _ h R _ he) hw hs hlower hc
  by_contra hbad
  have hw' : ∀ t ∈ (layer p Q u.1).support, t h ≤ z h-1 := by
    intro t hT
    obtain ⟨hQ,hwt⟩ := (mem_layer ..).mp hT
    by_contra! hg
    apply hbad
    rw [← hwt,hq.2 _ hQ (by omega),slot_weight]
  have := plain_le hf hw' R _ he
  omega

end ABCHeight.InverseWitt.TopTerm
end

section
/-! # The digit inequality from two applications of the ordinary boundary coefficient -/

namespace ABCHeight.InverseWitt.TopTerm

open MvPolynomial Finset Mesh
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i b : ℕ} {Q R : MP k} {z d : Exp}

lemma pure_shift (F : Flag p h (p*n) (p*m) Q z N i d) (hh : 0 < h)
    (hdiv : p ∣ i) (hQ : Pure h (z h) Q) (hz : 0 < z h) :
    ScaledBudget p h (z h) n m := by
  obtain ⟨I,hi⟩ := hdiv
  let k₀ := p^(h-1)*z h
  let T := tailWt p d
  have hp := (Fact.out : p.Prime).pos
  have hk : p*k₀ = p^h*z h := by
    unfold k₀
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have hI : k₀+T ≤ I := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_add,hk,← hi]
    exact F.leIndex
  have hJ : (h+1)*k₀ ≤ I+d 0+T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,hk,add_assoc,mul_add,← hi]
    have H := F.lower
    rwa [Index,end_wt_split] at H
  obtain ⟨u,v,hd,_,hu,hv,_⟩ := endpoint_split_at F.small F.other F.endSize F.lead
  rw [hi,← mul_add] at hu hv
  have hn := Nat.le_of_mul_le_mul_left hu hp
  have hm := Nat.le_of_mul_le_mul_left hv hp
  let a := n-I
  let b := m-I
  let x := I-(k₀+T)
  let y := I+d 0+T-(h+1)*k₀
  let D := a+b-d 0
  have ha : n = I+a := by unfold a; omega
  have hb : m = I+b := by unfold b; omega
  have hx : I = k₀+T+x := by unfold x; omega
  have hy : I+d 0+T = (h+1)*k₀+y := by unfold y; omega
  have hD : d 0+D = a+b := by unfold D; omega
  have hsum : n+m = (h+2)*k₀+(x+y+D) := by
    rw [show h+2=(h+1)+1 from rfl,add_mul,one_mul]
    omega
  have hnA : n = p^(h-1)*z h+(x+(a+T)) := by change n=k₀+(x+(a+T)); omega
  have hn' : p*n = i+p*a := by rw [ha,mul_add,hi]
  have hm' : p*m = i+p*b := by rw [hb,mul_add,hi]
  have hi' : i = p^h*z h+p*T+p*x := by rw [hi,hx,mul_add,mul_add,hk]
  intro j hj hw hf
  change (h+2)*k₀+j ≤ n+m
  by_contra! hbad
  have hxj : x < j := by omega
  have hF := (lowerCapacity_mono p h (Nat.mul_le_mul_left p hxj.le)).trans_lt hf
  have h0 : (⟨i,d⟩ : EndTerm) ∈ endFace p N (residueIndex p Q z) (chart p h Q) i d :=
    endFace_mem.mpr ⟨⟨F.lead.1,rfl⟩,rfl⟩
  have he : i = p^h*z h := force_index F h0 hQ hz hi' hF
  have hx0 : x = 0 := by
    have hu : p*x = 0 := by omega
    exact (Nat.mul_eq_zero.mp hu).resolve_left hp.ne'
  rw [hx0,zero_add] at hnA
  have hj' := Spine.low_remove (x := 0) (A := a+T) (by rwa [zero_add] : n =
    p^(h-1)*z h+(0+(a+T))) hj hw
  rw [zero_add] at hj'
  have ht : T = 0 := by
    have hu : p*T = 0 := by omega
    exact (Nat.mul_eq_zero.mp hu).resolve_left hp.ne'
  rw [ht,add_zero] at hj'
  have hdeg := F.lead.endPoly_upper F.other F.endSize
  rw [hm'] at hdeg
  have hg : j ≤ D := by
    refine F.lead.coeff_gap hdeg hD ?_ hj' ?_
    · intro u hu
      have hle := F.small u.1 (endFace_mem.mp hu).1.1.1
      rw [(F.lead.face_index hu).1,hn'] at hle
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left hle) hp
    · intro u hu hs
      have hts : tailWt p u.2 = 0 := (F.lead.endFace_data hu).2.1.trans ht
      have hiu : u.1 = p^h*z h+p*tailWt p u.2+p*deltaFace d u := by
        rw [(F.lead.face_index hu).1,he,hts,mul_zero,add_zero]
      have hcu := (lowerCapacity_mono p h (Nat.mul_le_mul_left p hs)).trans_lt hf
      have hu' := force_index F hu hQ hz hiu hcu
      rw [hts,mul_zero,add_zero,hu'] at hiu
      exact (Nat.mul_eq_zero.mp (show p*deltaFace d u = 0 by omega)).resolve_left hp.ne'
  omega

lemma pure_budget (hQ : Box (h+1) p (p*n) Q) (hR : Box (h+1) p (p*m) R)
    (he : OnInverse p Q R) (hu : Pure h b Q) (hh : 0 < h) (hb : 0 < b) :
    ScaledBudget p h b n m := by
  let z := Finsupp.single h b
  have hf : ∀ e ∈ Q.support, Fits (h+1) e := fun _ h => (hQ _ h).1
  obtain ⟨N,i,d,F⟩ := flag_exists hf (fun _ h => (hQ _ h).2) (fun _ h => (hR _ h).2)
    he hu.1
  have hd : p ∣ i := Nat.dvd_of_mod_eq_zero (by
    rw [F.residue,Finsupp.single_eq_of_ne hh.ne,Nat.zero_mod])
  have ht : (Finsupp.single h b : Exp) h = b := Finsupp.single_eq_same
  have H := pure_shift F hh hd (by rw [ht]; exact hu) (by rw [ht]; exact hb)
  rwa [ht] at H

end ABCHeight.InverseWitt.TopTerm
end

section
/-!
# All degree pairs of inverse principal Witt units

A normalized highest coefficient eliminates the free shift. Together
with the constructive scalar recursion this gives the full region.
-/

namespace ABCHeight.InverseWitt

open Mesh Finset TopTerm Spine
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m r b U : ℕ}

theorem RegionPoint.budget (H : RegionPoint k p h b r n m)
    (hh : 0 < h) (hb : 0 < b) :
    ScaledBudget p h b ((n-r)/p) ((m-r)/p) := by
  obtain ⟨Q,R,z,hQ,hm,he,hz,hb',hr⟩ := H
  have hf : ∀ e ∈ Q.support, Fits (h+1) e := fun _ h => (hQ _ h).1
  obtain ⟨P,hP⟩ := strip_exists p r Q
  obtain ⟨y,hy,hy'⟩ := hP.lift hz ((wt_mod p z).trans hr)
  have htop : y h = b := by
    rw [hy',Finsupp.add_apply,Finsupp.single_eq_of_ne (ne_of_gt hh),zero_add] at hb'
    exact hb'
  have hw : Box (h+1) p (p*((n-r)/p)) P := by
    intro e ht
    have hu : wt p e ∈ weights p P := mem_image_of_mem _ ht
    exact ⟨hP.fits hf _ ht,round_allowance (hP.mod_zero hu)
      (weights_le (fun _ h => (hQ _ h).2) (r+wt p e) (hP.pushIndex hu).1)⟩
  have ho := hP.other hf (chart_opposite hf hm he)
  obtain ⟨t,ht,ht'⟩ := P.support.exists_max_image (fun e => e h) ⟨y,hy⟩
  have hle : b ≤ t h := by rw [← htop]; exact ht' _ hy
  obtain ⟨A,B,hA,hB,he',hc⟩ := isolate hw ho ht ht'
  have huu := pure_budget hA hB he' hc hh (hb.trans_le hle)
  intro j hj hw' hf'
  exact (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hle)) _).trans (huu j hj hw' hf')

theorem region_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧ ScaledBudget p h b ((n-r)/p) ((m-r)/p) := by
  constructor
  · intro H
    exact ⟨(H.ends hh).1,(H.ends hh).2,H.budget hh hb⟩
  · rintro ⟨hn,hm,H⟩
    exact scaled_possible hh hb hr hn hm H

theorem frontier_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (H : Threshold p h U) :
    RegionPoint k p h b r n m ↔
      r+p^h*b ≤ n ∧ r+p^h*b ≤ m ∧
      (h+2)*(p^(h-1)*b) + greedy p (h-1) ((n-r)/p) U ≤ (n-r)/p + (m-r)/p := by
  rw [region_iff hh hb hr,H.scaled]

end ABCHeight.InverseWitt
end

section
/-! # The minimum opposite weight at every feasible first weight -/

namespace ABCHeight.InverseWitt

open Finset Spine
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m r b U : ℕ}

theorem threshold_exists (hh : 0 < h) : ∃ U, Threshold p h U := by
  have hp := (Fact.out : p.Prime)
  have he : p^h ≤ lowerCapacity p h (p*p^(h-1)) := by
    rw [← pow_succ',Nat.sub_add_cancel hh]
    have hw := single_le_sum (s := range h)
      (f := fun i => p^i*(p^h/p^i)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hh)
    simpa only [lowerCapacity,pow_zero,Nat.div_one,one_mul] using hw
  have H : ∃ t, p^h ≤ lowerCapacity p h (p*t) := ⟨_,he⟩
  let t := Nat.find H
  have ht : p^h ≤ lowerCapacity p h (p*t) := Nat.find_spec H
  have hu : t ≤ p^(h-1) := Nat.find_min' H he
  have ht' : 0 < t := by
    by_contra! hbad
    rw [Nat.eq_zero_of_le_zero hbad] at ht
    exact (not_le_of_gt (pow_pos hp.pos h)) (by simpa [lowerCapacity] using ht)
  refine ⟨t-1,by omega,?_,by rw [Nat.sub_add_cancel ht']; exact ht⟩
  by_contra! hu'
  have : t ≤ t-1 := Nat.find_min' H hu'
  omega

def minimumOpposite (p h b r n U : ℕ) :=
  let N := (n-r)/p
  let L := p^(h-1)*b
  r+p*max L ((h+2)*L + greedy p (h-1) N U - N)

theorem minimum_iff (hh : 0 < h) (hb : 0 < b) (hr : r < p)
    (hn : r+p^h*b ≤ n) (H : Threshold p h U) :
    RegionPoint k p h b r n m ↔ minimumOpposite p h b r n U ≤ m := by
  have hp := (Fact.out : p.Prime)
  rw [frontier_iff hh hb hr H,and_iff_right hn]
  let L := p^(h-1)*b
  let N := (n-r)/p
  let D := (h+2)*L + greedy p (h-1) N U
  have hl : p*L = p^h*b := by
    unfold L
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
  change r+p^h*b ≤ m ∧ D ≤ N+(m-r)/p ↔ r+p*max L (D-N) ≤ m
  rw [← hl]
  constructor
  · rintro ⟨hm,hD⟩
    have hu : D-N ≤ (m-r)/p := Nat.sub_le_iff_le_add'.mpr hD
    rw [Nat.le_div_iff_mul_le hp.pos,mul_comm] at hu
    rcases max_choice L (D-N) with he|he <;> rw [he] <;> omega
  · intro hm
    have hn' := Nat.mul_le_mul_left p (le_max_left L (D-N))
    have hu := Nat.mul_le_mul_left p (le_max_right L (D-N))
    have hd : D-N ≤ (m-r)/p := by
      rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
      omega
    omega

end ABCHeight.InverseWitt
end

/-! # Kernel axiom reports for the main statements -/

#print axioms ABCHeight.InverseWitt.Leading.pivot
#print axioms ABCHeight.InverseWitt.plane_support
#print axioms ABCHeight.InverseWitt.Leading.coeff_gap
#print axioms ABCHeight.InverseWitt.Spine.span_of_pays
#print axioms ABCHeight.InverseWitt.scaled_possible
#print axioms ABCHeight.InverseWitt.Spine.greedy_max
#print axioms ABCHeight.InverseWitt.TopTerm.isolate
#print axioms ABCHeight.InverseWitt.TopTerm.force_index
#print axioms ABCHeight.InverseWitt.TopTerm.pure_shift
#print axioms ABCHeight.InverseWitt.region_iff
#print axioms ABCHeight.InverseWitt.frontier_iff
#print axioms ABCHeight.InverseWitt.threshold_exists
#print axioms ABCHeight.InverseWitt.minimum_iff
