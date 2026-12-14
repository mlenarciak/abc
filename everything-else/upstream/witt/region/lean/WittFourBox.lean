import WittFirstShape

/-! # Products and sums with both slot support and degree control -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
open scoped Pointwise

variable {p n m j : ℕ} {k : Type*} [Field k] {P Q : MP k}

def SlotBound (p n : ℕ) (Q : MP k) : Prop :=
  ∀ e ∈ Q.support, Fits 3 e ∧ wt p e ≤ n

lemma SlotBound.mono (h : SlotBound p n Q) (hn : n ≤ m) : SlotBound p m Q :=
  fun _ he => ⟨(h _ he).1,(h _ he).2.trans hn⟩

lemma SlotBound.const (p : ℕ) (c : k) : SlotBound p 0 (C c) := by
  classical
  intro e he
  rw [support_C] at he
  split at he
  · exact (notMem_empty e he).elim
  · rw [mem_singleton.mp he]
    simp [Fits,wt]

lemma SlotBound.one (p : ℕ) : SlotBound p 0 (1 : MP k) := by simpa using SlotBound.const p (1:k)
lemma SlotBound.zero (p n : ℕ) : SlotBound p n (0 : MP k) := by simp [SlotBound]

lemma SlotBound.var (p : ℕ) (hj : j < 3) : SlotBound p (p^j) (X j : MP k) := by
  intro e he
  rw [support_X,mem_singleton] at he
  subst e
  constructor
  · intro i hi
    have := mem_singleton.mp (Finsupp.support_single_subset hi)
    omega
  · rw [slot_weight,mul_one]

lemma SlotBound.add (h : SlotBound p n P) (g : SlotBound p n Q) :
    SlotBound p n (P+Q) := by
  intro e he
  exact (mem_union.mp (support_add he)).elim (h e) (g e)

lemma SlotBound.sub (h : SlotBound p n P) (g : SlotBound p n Q) :
    SlotBound p n (P-Q) := by
  intro e he
  by_cases hh : e ∈ P.support
  · exact h _ hh
  apply g
  by_contra ht
  rw [mem_support_iff] at he
  exact he (by simp [notMem_support_iff.mp hh,notMem_support_iff.mp ht])

lemma SlotBound.mul (h : SlotBound p n P) (g : SlotBound p m Q) :
    SlotBound p (n+m) (P*Q) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  obtain ⟨hu,hv⟩ := h _ ha
  obtain ⟨hw,hz⟩ := g _ hb
  refine ⟨?_,by rw [wt_add]; exact Nat.add_le_add hv hz⟩
  intro i hi
  rw [Finsupp.support_add_eq_union,mem_union] at hi
  exact hi.elim (hu i) (hw i)

lemma SlotBound.pow (h : SlotBound p n P) (r : ℕ) :
    SlotBound p (n*r) (P^r) := by
  induction r with
  | zero => rw [pow_zero,mul_zero]; exact SlotBound.one p
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma SlotBound.sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (h : ∀ i ∈ s, SlotBound p n (f i)) : SlotBound p n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact SlotBound.zero p n
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

end ABCHeight.WittArc
