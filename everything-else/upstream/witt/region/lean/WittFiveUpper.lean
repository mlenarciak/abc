import WittFiveGuard
import WittStretchGap
import WittExactRound

/-!
# A family of integral excess bounds at all available scales

For allowances n and m after stripping the zeroth-coordinate residue
and dividing by p, write n+m=(h+2)K+E. If n or m has a residue modulo
p^(e+1) exceeding E, the lower-coordinate capacity at p*(E+p^e) must
already reach p^h.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

def HasseBounds (p h b n m : ℕ) : Prop :=
  p^(h-1)*b ≤ n ∧ p^(h-1)*b ≤ m ∧
  ∃ E, n+m = (h+2)*(p^(h-1)*b)+E ∧
    ∀ e, e+2 ≤ h → lowerCapacity p h (p*(E+p^e)) < p^h →
      n%p^(e+1) ≤ E ∧ m%p^(e+1) ≤ E

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q R : MP k} {z d : Exp}

lemma Flag.hasse_le (F : Flag p h (p*n) (p*m) Q z N i d) (hh : 0 < h)
    (gap : StretchGapAt k p h Q z N)
    (hdiv : p ∣ i) :
    HasseBounds p h (z h) n m := by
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
  refine ⟨by omega,by omega,x+y+D,?_,?_⟩
  · change n+m = (h+2)*k₀+(x+y+D)
    rw [show h+2=(h+1)+1 from rfl,add_mul,one_mul]
    omega
  intro e he hsmall
  have hk' : p^(e+1)*(p^(h-(e+2))*z h) = k₀ := by
    unfold k₀
    rw [← mul_assoc,← pow_add,show e+1+(h-(e+2))=h-1 by omega]
  have hb₀ : n+m = p^(e+1)*((h+2)*(p^(h-(e+2))*z h))+(x+y+D) := by
    rw [mul_left_comm,hk',show h+2=(h+1)+1 from rfl,add_mul,one_mul]
    omega
  have hn' : p*n = i+p*a := by rw [ha,mul_add,hi]
  have hm' : p*m = i+p*b := by rw [hb,mul_add,hi]
  have hi' : i = p^h*z h+p*T+p*x := by rw [hi,hx,mul_add,mul_add,hk]
  have hidx : Index p i d = (h+1)*(p^h*z h)+p*y := by
    rw [Index,end_wt_split,hi,← mul_add,← add_assoc,hy,mul_add,mul_left_comm,hk]
  have hmul : p^(e+1) ∣ k₀ := ⟨_,hk'.symm⟩
  have hg : n%p^(e+1) ≤ x+y+D ∨ m%p^(e+1) ≤ x+y+D := by
    rw [ha,hb,hx,residue_rewrite hmul,residue_rewrite hmul]
    exact F.hasse_guard hh gap hi' hidx hn' hm' hD (hsmall.trans_le (Nat.le_add_right ..))
  rcases hg with hg|hg
  · exact ⟨hg,hasse_complement (pow_pos hp _) ((Nat.add_comm m n).trans hb₀) hg⟩
  · exact ⟨hasse_complement (pow_pos hp _) hb₀ hg,hg⟩

theorem hasse_upper (hh : 0 < h) (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support) :
    HasseBounds p h (z h) ((n-z 0%p)/p) ((m-z 0%p)/p) := by
  let r := z 0%p
  obtain ⟨P,H⟩ := strip_exists p r Q
  obtain ⟨y,hy,hy'⟩ := H.lift hz (wt_mod p z)
  have htop : y h = z h := by
    rw [hy',Finsupp.add_apply,Finsupp.single_eq_of_ne (ne_of_gt hh),zero_add]
  have hw : ∀ i ∈ weights p P, i ≤ p*((n-r)/p) :=
    fun i hi => round_allowance (H.mod_zero hi) (weights_le hn (r+i) (H.pushIndex hi).1)
  have ho := H.other hQ (chart_opposite hQ hm he)
  obtain ⟨N,i,d,F,G⟩ := flag_with_stretch (H.fits hQ) hw ho hy
    (stretchGap_eventually h P y)
  have hd : p ∣ i := Nat.dvd_of_mod_eq_zero (H.mod_zero (mem_filter.mp F.lead.1.1).1)
  rw [← htop]
  exact F.hasse_le hh G hd

end ABCHeight.WittArc
