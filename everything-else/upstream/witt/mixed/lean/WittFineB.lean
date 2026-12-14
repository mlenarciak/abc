import InverseWittMixedBound

/-! # The second residue in the ordinary Witt chart -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Fine

open Finset MvPolynomial
open scoped Pointwise

variable {k : Type*} [Field k] {p a b j : ℕ} {d : Exp} {Q R : MP k}

def Tone (p a : ℕ) (Q : MP k) : Prop :=
  ∀ d ∈ Q.support, d 0 ≡ a [MOD p]

lemma Tone.mono (h : Tone p a Q) (ha : a ≡ b [MOD p]) : Tone p b Q :=
  fun _ hd => (h _ hd).trans ha

lemma Tone.constant (p : ℕ) (c : k) : Tone p 0 (C c) := by
  intro d hd
  rw [← monomial_zero'] at hd
  rw [mem_singleton.mp (support_monomial_subset hd)]
  exact Nat.ModEq.rfl

lemma Tone.var (p j : ℕ) : Tone p (if j=0 then 1 else 0) (X j : MP k) := by
  intro d hd
  rw [support_X,mem_singleton] at hd
  rw [hd,Finsupp.single_apply]

lemma Tone.add (H : Tone p a Q) (G : Tone p a R) : Tone p a (Q+R) := by
  intro d hd
  exact (mem_union.mp (support_add hd)).elim (H d) (G d)

lemma Tone.mul (H : Tone p a Q) (G : Tone p b R) : Tone p (a+b) (Q*R) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [Finsupp.add_apply]
  exact (H x hx).add (G y hy)

lemma Tone.sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (H : ∀ i ∈ s, Tone p a (f i)) : Tone p a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tone]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (H i (mem_insert_self ..)).add (ih fun t ht => H t (mem_insert_of_mem ht))

lemma Tone.pow (H : Tone p a Q) (r : ℕ) : Tone p (a*r) (Q^r) := by
  induction r with
  | zero =>
    rw [pow_zero,mul_zero]
    simpa using Tone.constant p (1:k)
  | succ r ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul H

def raiseZero (p : ℕ) : MP k →+* MP k :=
  eval₂Hom C (fun j => if j=0 then X j ^ p else X j)

lemma tone_raise (p : ℕ) (Q : MP k) : Tone p 0 (raiseZero p Q) := by
  have hv (j : ℕ) : Tone p 0 (raiseZero p (X j : MP k)) := by
    rw [raiseZero,eval₂Hom_X']
    by_cases h : j=0
    · subst j
      rw [ite_eq_left rfl]
      refine ((Tone.var p 0).pow p).mono ?_
      simp [Nat.ModEq]
    · rw [ite_eq_right h]
      simpa only [ite_eq_right h] using Tone.var (k:=k) p j
  have hm (e : Exp) (c : k) : Tone p 0 (raiseZero p (monomial e c)) := by
    induction e using Finsupp.induction with
    | zero =>
      rw [monomial_zero',raiseZero,eval₂Hom_C]
      exact Tone.constant p _
    | single_add j r e _ _ ih =>
      rw [monomial_single_add,map_mul,map_pow]
      simpa only [zero_mul,zero_add] using ((hv j).pow r).mul ih
  rw [Q.as_sum,map_sum]
  exact Tone.sum (fun _ _ => hm _ _)

open WittVector
variable [Fact p.Prime] [CharP k p]

lemma head_B {S : Type*} [CommRing S] [CharP S p] (W : WittVector p S) :
    B W = 1 + verschiebung (W * WittVector.frobenius (B W)) := by
  rw [verschiebung_mul_frobenius]
  linear_combination mul_B W

lemma first_B {S : Type*} [CommRing S] [CharP S p] (W : WittVector p S) : (B W).coeff 1 = W.coeff 0 := by
  rw [head_B,← map_one (teichmuller p),teich_add_V _ _ 0,mul_coeff_zero,
    coeff_frobenius_charP,B_zero,one_pow,mul_one]

lemma extra_B {S : Type*} [CommRing S] [CharP S p] (W : WittVector p S) (j : ℕ) :
    (B W).coeff (j+2) =
      (drop W + drop (B (WittVector.frobenius W))*WittVector.frobenius W).coeff j := by
  have hb : WittVector.frobenius (B W) = B (WittVector.frobenius W) := by
    rw [frobenius_eq_map_frobenius,B_map]
  have hv : B (WittVector.frobenius W) =
      1+verschiebung (drop (B (WittVector.frobenius W))) := by
    simpa only [B_zero,map_one] using (split_W (B (WittVector.frobenius W))).symm
  have ht : W * WittVector.frobenius (B W) =
      teichmuller p (W.coeff 0) +
      verschiebung (drop W + drop (B (WittVector.frobenius W))*WittVector.frobenius W) := by
    rw [hb]
    conv_lhs => rw [hv,mul_add,mul_one]
    rw [map_add,verschiebung_mul_frobenius,← add_assoc,split_W,mul_comm W]
  rw [head_B,← map_one (teichmuller p),teich_add_V _ _ (j+1),ht,teich_add_V]

lemma tone_B (p : ℕ) [Fact p.Prime] [CharP k p] (i : ℕ) :
    Tone p (if i=1 then 1 else 0) ((B (WittVector.mk p X : WittVector p (MP k))).coeff i) := by
  let W := (WittVector.mk p X : WittVector p (MP k))
  change Tone p _ ((B W).coeff _)
  match i with
  | 0 =>
    rw [B_zero]
    simpa using Tone.constant p (1:k)
  | 1 =>
    rw [first_B]
    simpa [W] using Tone.var (k:=k) p 0
  | j+2 =>
    let V := (WittVector.mk p (fun i => if i=0 then X i else (X i)^p) : WittVector p (MP k))
    have hw : WittVector.map (raiseZero p) (drop W) = drop W := by
      ext1 i
      simp only [WittVector.map_coeff,drop_coeff,W,coeff_mk,raiseZero,eval₂Hom_X',
        Nat.succ_ne_zero,ite_false]
    have hv : WittVector.map (raiseZero p) V = WittVector.frobenius W := by
      ext1 i
      rw [WittVector.map_coeff,coeff_frobenius_charP]
      simp only [V,W,coeff_mk,raiseZero]
      split
      · rw [eval₂Hom_X',ite_eq_left ‹_›]
      · rw [map_pow,eval₂Hom_X',ite_eq_right ‹_›]
    have he := tone_raise p ((drop W + drop (B V)*V).coeff j)
    rw [← WittVector.map_coeff,map_add,map_mul,hw,drop_map,B_map,hv,← extra_B] at he
    simpa using he

end ABCHeight.InverseWitt.Mixed.Fine
