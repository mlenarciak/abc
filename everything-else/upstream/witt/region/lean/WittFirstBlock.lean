import WittFirstInverse
import WittFirstStair
import WittLowerSlots
import WittFlagStrip

/-!
# Monomials in blocks of a fixed p-power weight

A block of ordinary cost p^h may realize any opposite weight b p^h
with 1 ≤ b ≤ h+1. The gap below the leading term is at least p^h.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {h j a b r d D W : ℕ} {e : Exp} {R : MP k}

structure GapSlots (p : ℕ) [Fact p.Prime] (h W D : ℕ) (e : Exp) (R : MP k) : Prop where
  fits : Fits h e
  pair : Presents p (monomial e 1) R
  val : ReversalGap p W D R

omit [CharP k p] in
lemma GapSlots.unit (h D : ℕ) : GapSlots p h 0 D 0 (1 : MP k) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    simp at hj
  · intro U V _ _ _
    simp
  · intro v
    exact ⟨1,by simp,fun _ _ => by simp⟩

omit [CharP k p] in
lemma GapSlots.mono (H : GapSlots p h W D e R)
    (hj : h ≤ j) (hd : d ≤ D) : GapSlots p j W d e R :=
  ⟨fun i hi => (H.fits i hi).trans_le hj,H.pair,H.val.of_le hd⟩

omit [CharP k p] in
lemma GapSlots.mul {f : Exp} {S : MP k} (H : GapSlots p h a D e R)
    (G : GapSlots p h b D f S) : GapSlots p h (a+b) D (e+f) (R*S) := by
  refine ⟨?_,?_,H.val.mul G.val⟩
  · intro i hi
    rw [Finsupp.support_add_eq_union,mem_union] at hi
    exact hi.elim (H.fits i) (G.fits i)
  · intro U V hu hv he
    rw [show (monomial (e+f) 1 : MP k) = monomial e 1 * monomial f 1 by
          rw [monomial_mul_monomial,one_mul],map_mul,map_mul,
        H.pair U V hu hv he,G.pair U V hu hv he]

lemma slot_block (i h : ℕ) (hi : i ≤ h) :
    ∃ (e : Exp) (R : MP k), GapSlots p (h+1) ((i+1)*p^h) (p^h) e R ∧
        wt p e = p^h := by
  have hw : p^i*p^(h-i) = p^h := by rw [← pow_add,Nat.add_sub_of_le hi]
  have H := (inverseTerm_gap (p := p) (k := k) i).pow_char (h-i)
  rw [mul_assoc,hw] at H
  refine ⟨Finsupp.single i (p^(h-i)),_,⟨?_,?_,H⟩,?_⟩
  · intro t ht
    have := mem_singleton.mp (Finsupp.support_single_subset ht)
    omega
  · rw [← X_pow_eq_monomial]
    intro U V hu hv he
    have ha := inverseTerm_presents (p := p) i 1 U V hu hv he
    rw [pow_one] at ha
    rw [map_pow,map_pow,ha]
  · rw [slot_weight,hw]

lemma block_pool (a h b : ℕ) (hb : b ≤ a*(h+1)) :
    ∃ (e : Exp) (R : MP k), GapSlots p (h+1) (b*p^h) (p^h) e R ∧
        wt p e ≤ a*p^h := by
  induction a generalizing b with
  | zero =>
    rw [zero_mul] at hb
    rw [Nat.eq_zero_of_le_zero hb,zero_mul]
    exact ⟨_,_,GapSlots.unit _ _,by simp [wt]⟩
  | succ a ih =>
    rw [Nat.succ_mul] at hb ⊢
    by_cases hle : b ≤ a*(h+1)
    · obtain ⟨e,R,H,hq⟩ := ih b hle
      exact ⟨e,R,H,hq.trans (Nat.le_add_right ..)⟩
    obtain ⟨e,R,H,hq⟩ := ih (a*(h+1)) le_rfl
    let i := b-a*(h+1)-1
    have hi : i ≤ h := by unfold i; omega
    obtain ⟨f,S,G,hw⟩ := slot_block (p := p) (k := k) i h hi
    have he := H.mul G
    rw [← add_mul,show a*(h+1)+(i+1)=b by unfold i; omega] at he
    exact ⟨_,_,he,by rw [wt_add,hw]; exact Nat.add_le_add_right hq _⟩

lemma fill_top (h a W : ℕ) (hw : p^h ∣ W) (hb : W ≤ (h+1)*(p^h*a)) :
    ∃ (e : Exp) (R : MP k), GapSlots p (h+1) W (p^h) e R ∧
        wt p e ≤ p^h*a := by
  obtain ⟨b,rfl⟩ := hw
  rw [mul_left_comm] at hb
  rw [mul_comm (h+1)] at hb
  rw [mul_comm _ b,mul_comm _ a]
  exact block_pool _ _ _ (Nat.le_of_mul_le_mul_left hb (pow_pos (Fact.out : p.Prime).pos h))

end ABCHeight.WittArc
