import WittFourArithmetic
import WittStretchGap
import WittExactRound

/-!
# A modular lower bound on the total excess
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial


variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q R : MP k} {z d : Exp}

lemma Flag.four_le (F : Flag p 2 (p*n) (p*m) Q z N i d)
    (gap : StretchGapAt k p 2 Q z N) (hdiv : p ∣ i) :
    p*z 2 ≤ n ∧ p*z 2 ≤ m ∧
      4*(p*z 2)+min ((p-1)/2) (n%p) ≤ n+m := by
  obtain ⟨I,hi⟩ := hdiv
  let k₀ := p*z 2
  let T := tailWt p d
  have hp := (Fact.out : p.Prime).pos
  have hk : p*k₀ = p^2*z 2 := by
    unfold k₀
    rw [← mul_assoc,sq]
  have hI : k₀+T ≤ I := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_add,hk,← hi]
    exact F.leIndex
  have hJ : 3*k₀ ≤ I+d 0+T := by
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
  let y := I+d 0+T-3*k₀
  let D := a+b-d 0
  have ha : n = I+a := by unfold a; omega
  have hb : m = I+b := by unfold b; omega
  have hx : I = k₀+T+x := by unfold x; omega
  have hy : I+d 0+T = 3*k₀+y := by unfold y; omega
  have hD : d 0+D = a+b := by unfold D; omega
  refine ⟨by omega,by omega,?_⟩
  have ht : n+m = 4*k₀+(x+y+D) := by omega
  by_cases hs : (p-1)/2 ≤ x+y+D
  · rw [ht]
    exact Nat.add_le_add_left ((min_le_left _ _).trans hs) _
  have hn' : p*n = i+p*a := by rw [ha,mul_add,hi]
  have hm' : p*m = i+p*b := by rw [hb,mul_add,hi]
  have hi' : i = p^2*z 2+p*T+p*x := by rw [hi,hx,mul_add,mul_add,hk]
  have hidx : Index p i d = 3*(p^2*z 2)+p*y := by
    rw [Index,end_wt_split,hi,← mul_add,← add_assoc,hy,mul_add,mul_left_comm,hk]
  have hsmall : 2*(x+y+D+1) < p^(2-1) := by rw [show 2-1=1 by rfl,pow_one]; omega
  have hcase := F.early_residue gap (by decide) hi' hidx hn' hm' hD hsmall
  have hg := early_budgets (h := 2) (tailWt_dvd p d) (dvd_mul_right p (z 2))
    hx hy hD hcase
  rw [ht]
  exact Nat.add_le_add_left ((min_le_right _ _).trans (ha.symm ▸ hg)) _

def FourBounds (p b n m : ℕ) : Prop :=
  p*b ≤ n ∧ p*b ≤ m ∧ 4*(p*b)+min ((p-1)/2) (n%p) ≤ n+m

theorem four_upper (hQ : ∀ e ∈ Q.support, Fits 3 e)
    (hn : ∀ e ∈ Q.support, wt p e ≤ n)
    (hm : ∀ e ∈ R.support, wt p e ≤ m) (he : OnInverse p Q R) (hz : z ∈ Q.support) :
    FourBounds p (z 2) ((n-z 0%p)/p) ((m-z 0%p)/p) := by
  let r := z 0%p
  obtain ⟨P,H⟩ := strip_exists p r Q
  obtain ⟨y,hy,hy'⟩ := H.lift hz (wt_mod p z)
  have htop : y 2 = z 2 := by
    rw [hy',Finsupp.add_apply,Finsupp.single_eq_of_ne (show (2:ℕ) ≠ 0 by decide),zero_add]
  have hw : ∀ i ∈ weights p P, i ≤ p*((n-r)/p) :=
    fun i hi => round_allowance (H.mod_zero hi) (weights_le hn (r+i) (H.pushIndex hi).1)
  have ho := H.other hQ (chart_opposite hQ hm he)
  obtain ⟨N,i,d,F,G⟩ := flag_with_stretch (H.fits hQ) hw ho hy
    (stretchGap_eventually 2 P y)
  have hd : p ∣ i := Nat.dvd_of_mod_eq_zero (H.mod_zero (mem_filter.mp F.lead.1.1).1)
  rw [← htop]
  exact F.four_le G hd

end ABCHeight.WittArc
