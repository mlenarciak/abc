import WittExactGuard

/-!
# Rounding both budgets by a common power
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial

lemma double_floor {p J E : ℕ} (hp : 0 < p) {n m : ℕ}
    (htotal : n+m = p*J+E) (hres : E < p-1 → n%p ≤ E ∨ m%p ≤ E) :
    J ≤ n/p + m/p := by
  have hn := Nat.mod_add_div n p
  have hm := Nat.mod_add_div m p
  have h1 := Nat.mod_lt n hp
  have h2 := Nat.mod_lt m hp
  by_contra! h
  have h3 := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ,mul_add] at h3
  have h4 := hres (by omega)
  omega

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m N i : ℕ} {Q : MP k} {z d : Exp}

lemma Flag.exact_le {e : ℕ} (F : Flag p h (p*n) (p*m) Q z N i d) (he : e+1 ≤ h)
    (gap : StretchGapAt k p h Q z N) (room : e+1 ≤ p^(h-(e+1)))
    (hdiv : p ∣ i) :
    (h+2)*(p^(h-(e+1))*z h) ≤ n/p^e + m/p^e := by
  obtain ⟨I,hi⟩ := hdiv
  let k₀ := p^(h-1)*z h
  let T := tailWt p d
  have hp := (Fact.out : p.Prime).pos
  have hk : p*k₀ = p^h*z h := by
    unfold k₀
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have hk' : p^e*(p^(h-(e+1))*z h) = k₀ := by
    unfold k₀
    rw [← mul_assoc,← pow_add,show e+(h-(e+1))=h-1 by omega]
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
  apply double_floor (E := x+y+D) (pow_pos hp _)
  · rw [mul_left_comm,hk',show h+2=(h+1)+1 from rfl,add_mul,one_mul]
    omega
  intro hsmall
  have hn' : p*n = i+p*a := by rw [ha,mul_add,hi]
  have hm' : p*m = i+p*b := by rw [hb,mul_add,hi]
  have hi' : i = p^h*z h+p*T+p*x := by rw [hi,hx,mul_add,mul_add,hk]
  have hidx : Index p i d = (h+1)*(p^h*z h)+p*y := by
    rw [Index,end_wt_split,hi,← mul_add,← add_assoc,hy,mul_add,mul_left_comm,hk]
  have hmul : p^e ∣ k₀ := ⟨_,hk'.symm⟩
  rw [ha,hb,hx,residue_rewrite hmul,residue_rewrite hmul]
  exact F.exact_guard he gap room hi' hidx hn' hm' hD hsmall

end ABCHeight.WittArc
