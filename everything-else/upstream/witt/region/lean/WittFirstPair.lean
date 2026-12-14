import WittFirstShape

/-!
# Attaining the first jump by a difference of two monomials

The correction matches the opposite leading weight of one highest
coordinate. Multiplication by the remaining power and by a zeroth
coordinate power preserves the certified gap.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {h q D d b r W : ℕ}

def FirstPair (k : Type*) [Field k] (p : ℕ) [Fact p.Prime]
    (h b r q D : ℕ) : Prop :=
  ∃ (z e : Exp) (Q R : MP k),
    Q = monomial z 1 - monomial e 1 ∧ z = Finsupp.single 0 r + Finsupp.single h b ∧
    z ∈ Q.support ∧ z h = b ∧ z 0 = r ∧
    (∀ y ∈ Q.support, Fits (h+1) y) ∧
    (∀ y ∈ Q.support, wt p y ≤ r+p^h*b+q) ∧
    (∀ y ∈ R.support, wt p y+D ≤ r+(h+1)*(p^h*b)) ∧
    Presents p Q R ∧ OnInverse p Q R

lemma highest_exp (hh : 0 < h) (hd : d ≤ h) (b r : ℕ) :
    ∃ (z : Exp) (R : MP k),
      z = Finsupp.single 0 r + Finsupp.single h b ∧ z h = b ∧ z 0 = r ∧
      GapSlots p (h+1) (r+(h+1)*(p^h*b)) (p^d) z R ∧ wt p z = r+p^h*b := by
  have H := (highest_block (p := p) (k := k) h b).mono le_rfl
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd)
  have G := (zero_block h r _).mul H
  rw [mul_assoc] at G
  refine ⟨_,_,rfl,?_,?_,G,?_⟩
  · rw [Finsupp.add_apply,Finsupp.single_eq_of_ne hh.ne',Finsupp.single_eq_same,zero_add]
  · rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne hh.ne,add_zero]
  · rw [wt_shift,slot_weight]

lemma correcting_exp (hh : 0 < h) (hd : d ≤ h) (hq : p^d ∣ q)
    (hc : p^h ≤ lowerCapacity p h q) (hb : 0 < b) (r : ℕ) :
    ∃ (e : Exp) (R : MP k), e h = b-1 ∧
      GapSlots p (h+1) (r+(h+1)*(p^h*b)) (p^d) e R ∧ wt p e ≤ r+p^h*b+q := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨z,S,_,hz,_,H,hw⟩ := highest_exp (p := p) (k := k) hh hd a r
  obtain ⟨e,R,G,hg⟩ := opposite_block (p := p) (k := k) hh hd hq hc
  have hv := H.mul (G.mono (Nat.le_succ h) le_rfl)
  rw [add_assoc,← mul_add,← Nat.mul_succ] at hv
  refine ⟨_,_,?_,hv,?_⟩
  · have he : e h = 0 := by
      by_contra ht
      exact lt_irrefl h (G.fits _ (Finsupp.mem_support_iff.mpr ht))
    rw [Finsupp.add_apply,hz,he,add_zero,Nat.succ_sub_one]
  · rw [wt_add,hw,Nat.mul_succ]
    omega

theorem first_pair [Infinite k] (hh : 0 < h) (hd : d ≤ h) (hq : p^d ∣ q)
    (hc : p^h ≤ lowerCapacity p h q) (hb : 0 < b) (r : ℕ) :
    FirstPair k p h b r q (p^d) := by
  obtain ⟨z,S,hz,hb',hr,H,hw⟩ := highest_exp (p := p) (k := k) hh hd b r
  obtain ⟨e,R,he,G,hg⟩ := correcting_exp (p := p) (k := k) hh hd hq hc hb r
  let Q : MP k := monomial z 1 - monomial e 1
  have hez : e ≠ z := by
    intro heq
    rw [heq,hb'] at he
    omega
  have hp : Presents p Q (S-R) := by
    intro U V hu hv he'
    unfold Q
    rw [map_sub,map_sub,H.pair U V hu hv he',G.pair U V hu hv he']
  have hcase (y : Exp) (hy : y ∈ Q.support) : y = z ∨ y = e := by
    by_contra! hne
    rw [mem_support_iff] at hy
    simp [Q,coeff_monomial,hne.1.symm,hne.2.symm] at hy
  have hle : p^d ≤ r+(h+1)*(p^h*b) := by
    have H₁ := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd
    have H₂ := Nat.le_mul_of_pos_right (p^h) hb
    have H₃ : p^h*b ≤ (h+1)*(p^h*b) := Nat.le_mul_of_pos_left (p^h*b) (Nat.succ_pos h)
    omega
  refine ⟨z,e,Q,S-R,rfl,hz,?_,hb',hr,?_,?_,?_,hp,hp.onInverse⟩
  · rw [mem_support_iff]
    simp [Q,coeff_monomial,hez]
  · intro y hy
    rcases hcase y hy with rfl|rfl
    · exact H.fits
    · exact G.fits
  · intro y hy
    rcases hcase y hy with rfl|rfl
    · omega
    · exact hg
  · intro y hy
    have hv := H.val.cancel G.val hle y hy
    omega

end ABCHeight.WittArc
