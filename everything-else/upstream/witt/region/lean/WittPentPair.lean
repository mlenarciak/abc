import WittPentAxis

/-! # Products and transposition of pairs with visible top coefficient -/

noncomputable section
namespace ABCHeight.WittArc.Pent

variable {p b c n m n' m' : ℕ} [Fact p.Prime] {k : Type*} [Field k]

def Pair (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (b n m : ℕ) : Prop :=
  ∃ (P Q : MP k) (v : k), v ≠ 0 ∧ Cost p n P ∧ Cost p m Q ∧
    Presents p P Q ∧ Visible P b v

lemma Pair.mono (H : Pair k p b n m)
    (hn : n ≤ n') (hm : m ≤ m') : Pair k p b n' m' := by
  obtain ⟨P,Q,v,hv,hP,hQ,he,ha⟩ := H
  exact ⟨P,Q,v,hv,hP.mono hn,hQ.mono hm,he,ha⟩

lemma Pair.swap [CharP k p] (H : Pair k p b n m) : Pair k p b m n := by
  obtain ⟨P,Q,v,hv,hP,hQ,he,ha⟩ := H
  refine ⟨Q,P,_,mul_ne_zero hv (pow_ne_zero b (neg_ne_zero.mpr one_ne_zero)),hQ,hP,?_,
    visible_inverse he hP ha⟩
  intro U V hu hv he'
  exact (he V U hv hu ((mul_comm V U).trans he')).symm

lemma Pair.mul (H : Pair k p b n m) (G : Pair k p c n' m') :
    Pair k p (b+c) (n+n') (m+m') := by
  obtain ⟨Q,R,v,hv,hQ,hR,he,hA⟩ := H
  obtain ⟨P,S,x,hx,hP,hS,hf,hC⟩ := G
  refine ⟨Q*P,R*S,v*x,mul_ne_zero hv hx,hQ.mul hP,hR.mul hS,?_,?_⟩
  · intro U V hu hv huv
    rw [map_mul,map_mul,he _ _ hu hv huv,hf _ _ hu hv huv]
  · intro t
    rw [map_mul,hA,hC,pow_add,mul_mul_mul_comm]

lemma Pair.pow (H : Pair k p b n m) (t : ℕ) :
    Pair k p (b*t) (n*t) (m*t) := by
  induction t with
  | zero =>
    simp only [mul_zero]
    exact ⟨1,1,1,one_ne_zero,Cost.one _,Cost.one _,
      fun _ _ _ _ _ => by rw [map_one,map_one],by intro t; simp⟩
  | succ t ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ]
    exact ih.mul H

lemma Twin.pair [CharP k p] [Infinite k] {P Q : MP k} (H : Twin p P Q)
    (hP : Cost p n P) (hQ : Cost p m Q)
    (ha : ∀ t : k, MvPolynomial.eval (axis t) P = t) :
    Pair k p 1 n m :=
  ⟨P,flipChart p k Q,1,one_ne_zero,hP,hQ.flip,H.to_presents hQ,
    by intro t; rw [ha,pow_one,one_mul]⟩

end ABCHeight.WittArc.Pent
