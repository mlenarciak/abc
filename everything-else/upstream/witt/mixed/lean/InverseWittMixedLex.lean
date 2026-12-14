import InverseWittFrontier
import Mathlib.Data.Finsupp.Lex

/-! # The rightmost lexicographic filtration of Witt translation -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed

open MvPolynomial Finset
open scoped Pointwise

variable {k : Type*} [Field k] {p h j : ℕ} {P Q : MP k} {a b : Exp}

/-- All monomials have exponent at most the specified one, comparing from the highest slot. -/
def Bound (a : Exp) (P : MP k) : Prop :=
  ∀ d ∈ P.support, toColex d ≤ toColex a

lemma Bound.constant (c : k) : Bound 0 (C c) := by
  classical
  intro d hd
  rw [support_C] at hd
  split at hd
  · exact False.elim (notMem_empty _ hd)
  · rw [mem_singleton.mp hd]

lemma Bound.var (j : ℕ) : Bound (Finsupp.single j 1) (X j : MP k) := by
  intro d hd
  rw [support_X] at hd
  rw [mem_singleton.mp hd]

lemma Bound.add (H : Bound a P) (G : Bound a Q) : Bound a (P+Q) := by
  intro d hd
  exact (mem_union.mp (support_add hd)).elim (H d) (G d)

lemma Bound.mul (H : Bound a P) (G : Bound b Q) : Bound (a+b) (P*Q) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  exact add_le_add (H x hx) (G y hy)

lemma Bound.sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (H : ∀ i ∈ s, Bound a (f i)) : Bound a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bound]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (H i (mem_insert_self ..)).add (ih fun t ht => H t (mem_insert_of_mem ht))

lemma Bound.power (H : Bound (Finsupp.single j 1) P) (r : ℕ) :
    Bound (Finsupp.single j r) (P^r) := by
  induction r with
  | zero =>
    rw [pow_zero,Finsupp.single_zero]
    simpa using (Bound.constant (1:k))
  | succ r ih =>
    rw [pow_succ,Finsupp.single_add]
    exact ih.mul H

lemma Bound.applyMono (f : MP k →+* MP k) (hc : ∀ c : k, f (C c) = C c)
    (hv : ∀ j < h, Bound (Finsupp.single j 1) (f (X j)))
    (d : Exp) (hd : Fits h d) (c : k) :
    Bound d (f (monomial d c)) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [monomial_zero',hc]
    exact Bound.constant _
  | single_add j r d _ hr ih =>
    rw [monomial_single_add,map_mul,map_pow]
    have hj : j < h :=
      hd j (by rw [Finsupp.support_add_eq_union,mem_union]; exact Or.inl (by simp [hr]))
    refine ((hv j hj).power r).mul (ih ?_)
    exact fun i hi => hd i (by rw [Finsupp.support_add_eq_union,mem_union]; exact Or.inr hi)

lemma Bound.substitute (H : Bound a P) (hf : ∀ d ∈ P.support, Fits h d)
    (f : MP k →+* MP k) (hc : ∀ c : k, f (C c) = C c)
    (hv : ∀ j < h, Bound (Finsupp.single j 1) (f (X j))) :
    Bound a (f P) := by
  rw [P.as_sum,map_sum]
  apply Bound.sum
  intro d hd e he
  exact (Bound.applyMono f hc hv d (hf _ hd) _ _ he).trans (H d hd)

lemma Bound.lower (h : ℕ) (H : ∀ d ∈ P.support, Fits h d) : Bound (Finsupp.single h 1) P := by
  intro d hd
  have he (j : ℕ) (hj : h ≤ j) : d j = 0 := by
    exact Finsupp.notMem_support_iff.mp (fun hmem => not_lt.mpr hj (H d hd j hmem))
  apply le_of_lt
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨h,?_,?_⟩
  · intro j hj
    change d j = Finsupp.single h 1 j
    rw [he j hj.le,Finsupp.single_eq_of_ne hj.ne']
  · change d h < Finsupp.single h 1 h
    rw [he h le_rfl,Finsupp.single_eq_same]
    exact Nat.one_pos

variable [Fact p.Prime] [Infinite k]

lemma translate_var (R : WittVector p k) (hj : j < h+1) :
    translated h (X j) R = X j + trim j (translated h (X j) R) := by
  have hf : ∀ d ∈ (X j : MP k).support, Fits (h+1) d := by
    intro d hd
    rw [support_X,mem_singleton] at hd
    subst d
    intro i hi
    simp at hi
    rwa [hi]
  apply MvPolynomial.funext
  intro v
  let W := WittVector.mk p v
  let V := WittVector.mk p fun i => if i < j then v i else 0
  rw [map_add,eval_X,eval_trim]
  change eval W.coeff _ = _ + eval V.coeff _
  rw [TopTerm.plain_eval hf,TopTerm.plain_eval hf,eval_X,eval_X]
  have ha := add_coeff_diff W V R j (fun i hi => (ite_eq_left hi).symm)
  have hz : V.coeff j = 0 := ite_eq_right (lt_irrefl _)
  rw [hz,sub_zero] at ha
  exact sub_eq_iff_eq_add.mp ha

lemma Bound.translate (H : Bound a P) (hf : ∀ d ∈ P.support, Fits (h+1) d)
    (R : WittVector p k) : Bound a (translated h P R) := by
  refine H.substitute hf _ (eval₂Hom_C _ _) ?_
  intro j hj
  change Bound _ (translated h (X j) R)
  rw [translate_var R hj]
  exact (Bound.var j).add (Bound.lower j fun _ he => mem_trim _ _ he)

end ABCHeight.InverseWitt.Mixed
