import WittLucasShift
import WittStretchGap
import WittExactRound

/-!
# An all-length shifted bound for individual binomial coefficients

The shift is fixed for the entire inequality. Once x is fixed, every
subdigit j in the translated allowance whose capacity fits imposes
the same lower bound on the total excess.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

def LucasBounds (p h b n m : ℕ) : Prop :=
  p^(h-1)*b ≤ n ∧ p^(h-1)*b ≤ m ∧
  ∃ E x y A, n+m = (h+2)*(p^(h-1)*b)+E ∧ n = p^(h-1)*b+(x+A) ∧ x+y ≤ E ∧
    ∀ j, ¬ p ∣ A.choose j → lowerCapacity p h (p*(x+j)) < p^h+p*y → x ≤ y ∧ j+2*x ≤ E

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q R : MP k} {z d : Exp}

lemma Flag.lucas_le (F : Flag p h (p*n) (p*m) Q z N i d) (hh : 0 < h)
    (gap : StretchGapAt k p h Q z N)
    (hdiv : p ∣ i) :
    LucasBounds p h (z h) n m := by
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
  refine ⟨by omega,by omega,x+y+D,x,y,a+T,?_,?_,by omega,?_⟩
  · change n+m = (h+2)*k₀+(x+y+D)
    rw [show h+2=(h+1)+1 from rfl,add_mul,one_mul]
    omega
  · change n=k₀+(x+(a+T))
    omega
  intro j hj hsmall
  have hn' : p*n = i+p*a := by rw [ha,mul_add,hi]
  have hm' : p*m = i+p*b := by rw [hb,mul_add,hi]
  have hi' : i = p^h*z h+p*T+p*x := by rw [hi,hx,mul_add,mul_add,hk]
  have hidx : Index p i d = (h+1)*(p^h*z h)+p*y := by
    rw [Index,end_wt_split,hi,← mul_add,← add_assoc,hy,mul_add,mul_left_comm,hk]
  exact F.lucas_shift hh gap hi' hidx hn' hm' hD hj hsmall

theorem lucas_upper (hh : 0 < h) (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support) :
    LucasBounds p h (z h) ((n-z 0%p)/p) ((m-z 0%p)/p) := by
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
  exact F.lucas_le hh G hd

end ABCHeight.WittArc
