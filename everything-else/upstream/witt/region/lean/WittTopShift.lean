import WittTopPivot

/-! # The shifted binomial inequality on the normalized polynomial -/

noncomputable section
namespace ABCHeight.WittArc.TopTerm

open MvPolynomial Finset Mesh
variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i b : ℕ} {Q R : MP k} {z d : Exp}

lemma pure_shift (F : Flag p h (p*n) (p*m) Q z N i d) (hh : 0 < h)
    (gap : StretchGapAt k p h Q z N)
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
  have hidx : Index p i d = (h+1)*(p^h*z h)+p*y := by
    rw [Index,end_wt_split,hi,← mul_add,← add_assoc,hy,mul_add,mul_left_comm,hk]
  intro j hj hw hf
  change (h+2)*k₀+j ≤ n+m
  by_contra! hbad
  have hxj : x < j := by omega
  have hF := (lowerCapacity_mono p h (Nat.mul_le_mul_left p hxj.le)).trans_lt hf
  have he := force_index F hQ hz hi' hF
  have hx0 : x = 0 := by
    have hu : p*x = 0 := by omega
    exact (Nat.mul_eq_zero.mp hu).resolve_left hp.ne'
  rw [hx0,zero_add] at hnA
  have hj' := Spine.low_remove (x := 0) (A := a+T) (by rwa [zero_add] : n =
    p^(h-1)*z h+(0+(a+T))) hj hw
  rw [zero_add] at hj'
  have hu := F.lucas_shift hh gap hi' hidx hn' hm' hD hj'
    (by rw [hx0,zero_add]; exact hf.trans_le (Nat.le_add_right _ _))
  omega

lemma pure_budget (hQ : Box (h+1) p (p*n) Q) (hR : Box (h+1) p (p*m) R)
    (he : OnInverse p Q R) (hu : Pure h b Q) (hh : 0 < h) (hb : 0 < b) :
    ScaledBudget p h b n m := by
  let z := Finsupp.single h b
  have hf : ∀ e ∈ Q.support, Fits (h+1) e := fun _ h => (hQ _ h).1
  have hn := weights_le (p' := p) (Q := Q) (b := p*n) (fun _ h => (hQ _ h).2)
  have ho := chart_opposite hf (m := p*m) (fun _ h => (hR _ h).2) he
  obtain ⟨N,i,d,F,G⟩ := flag_with_stretch hf hn ho hu.1
    (stretchGap_eventually h Q z)
  have hd : p ∣ i := Nat.dvd_of_mod_eq_zero (by
    rw [F.residue,Finsupp.single_eq_of_ne hh.ne,Nat.zero_mod])
  have ht : (Finsupp.single h b : Exp) h = b := Finsupp.single_eq_same
  have H := pure_shift F hh G hd (by rw [ht]; exact hu) (by rw [ht]; exact hb)
  rwa [ht] at H

end ABCHeight.WittArc.TopTerm
