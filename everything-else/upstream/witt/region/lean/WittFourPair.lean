import WittFourAxis
import WittFourRight

/-!
# Four-coordinate sections with the highest exponent visible on both sides
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial
variable {p b c n m n' m' u : ℕ} [Fact p.Prime] {k : Type*} [Field k]

def AxisPair (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (b n m : ℕ) : Prop :=
  ∃ (Q R : MP k) (v w : k), v ≠ 0 ∧ w ≠ 0 ∧
    SlotBound p (p*n) Q ∧ SlotBound p (p*m) R ∧
    Presents p Q R ∧ highAxis k Q = C v * X^b ∧ highAxis k R = C w * X^b

lemma AxisPair.mono (H : AxisPair k p b n m)
    (hn : n ≤ n') (hm : m ≤ m') : AxisPair k p b n' m' := by
  obtain ⟨Q,R,v,w,hv,hw,hQ,hR,he⟩ := H
  exact ⟨Q,R,v,w,hv,hw,hQ.mono (Nat.mul_le_mul_left _ hn),
    hR.mono (Nat.mul_le_mul_left _ hm),he⟩

lemma AxisPair.swap (H : AxisPair k p b n m) : AxisPair k p b m n := by
  obtain ⟨Q,R,v,w,hv,hw,hQ,hR,he,hA,hB⟩ := H
  refine ⟨R,Q,w,v,hw,hv,hR,hQ,?_,hB,hA⟩
  intro U V hu hv he'
  exact (he V U hv hu ((mul_comm V U).trans he')).symm

lemma AxisPair.mul (H : AxisPair k p b n m) (G : AxisPair k p c n' m') :
    AxisPair k p (b+c) (n+n') (m+m') := by
  obtain ⟨Q,R,v,w,hv,hw,hQ,hR,he,hA,hB⟩ := H
  obtain ⟨P,S,x,y,hx,hy,hP,hS,hf,hC,hD⟩ := G
  refine ⟨Q*P,R*S,v*x,w*y,mul_ne_zero hv hx,mul_ne_zero hw hy,
    by rw [mul_add]; exact hQ.mul hP,by rw [mul_add]; exact hR.mul hS,?_,?_,?_⟩
  · intro U V hu hv huv
    rw [map_mul,map_mul,he _ _ hu hv huv,hf _ _ hu hv huv]
  · rw [map_mul,map_mul,hA,hC,pow_add,mul_mul_mul_comm]
  · rw [map_mul,map_mul,hB,hD,pow_add,mul_mul_mul_comm]

lemma AxisPair.pow (H : AxisPair k p b n m) (t : ℕ) :
    AxisPair k p (b*t) (n*t) (m*t) := by
  induction t with
  | zero =>
    simp only [mul_zero]
    exact ⟨1,1,1,1,one_ne_zero,one_ne_zero,SlotBound.one _,SlotBound.one _,
      fun _ _ _ _ _ => by rw [map_one,map_one],by simp,by simp⟩
  | succ t ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul H

variable [CharP k p] [Infinite k]

lemma axisPoly (hu : u ≤ p) : AxisPair k p 1 (p+u) (3*p-fourSave p u) := by
  have hp := (Fact.out : p.Prime).pos
  have ht : 2*p-u ≠ 0 := by omega
  refine ⟨_,_,1,-1,one_ne_zero,neg_ne_zero.mpr one_ne_zero,
    four_left hu,four_right hu,fourPoly_presents _,?_,?_⟩
  · rw [fourPoly_map]
    simp [fourPoly,highAxis_var,zero_pow ht]
  · rw [fourPoly_map,highAxis_opp (by decide : 0 ≤ 2),highAxis_opp (by decide : 1 ≤ 2),
      highAxis_opp (by decide : 2 ≤ 2)]
    simp [fourPoly,zero_pow ht]

end ABCHeight.WittArc
