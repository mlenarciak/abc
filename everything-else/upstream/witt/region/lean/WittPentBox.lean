import WittLucasPrice
import WittLowerSlots

/-! # Products and sums with both slot support and degree control -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open Finset MvPolynomial
open scoped Pointwise

variable {p n m j : ℕ} {k : Type*} [Field k] {P Q : MP k}

def Box (p n : ℕ) (Q : MP k) : Prop :=
  ∀ e ∈ Q.support, Fits 4 e ∧ wt p e ≤ n

lemma Box.mono (h : Box p n Q) (hn : n ≤ m) : Box p m Q :=
  fun _ he => ⟨(h _ he).1,(h _ he).2.trans hn⟩

lemma Box.const (p : ℕ) (c : k) : Box p 0 (C c) := by
  classical
  intro e he
  rw [support_C] at he
  split at he
  · exact (notMem_empty e he).elim
  · rw [mem_singleton.mp he]
    simp [Fits,wt]

lemma Box.one (p : ℕ) : Box p 0 (1 : MP k) := by simpa using Box.const p (1:k)
lemma Box.zero (p n : ℕ) : Box p n (0 : MP k) := by simp [Box]

lemma Box.var (p : ℕ) (hj : j < 4) : Box p (p^j) (X j : MP k) := by
  intro e he
  rw [support_X,mem_singleton] at he
  subst e
  constructor
  · intro i hi
    have := mem_singleton.mp (Finsupp.support_single_subset hi)
    omega
  · rw [slot_weight,mul_one]

lemma Box.add (h : Box p n P) (g : Box p n Q) :
    Box p n (P+Q) := by
  intro e he
  exact (mem_union.mp (support_add he)).elim (h e) (g e)

lemma Box.sub (h : Box p n P) (g : Box p n Q) :
    Box p n (P-Q) := by
  intro e he
  by_cases hh : e ∈ P.support
  · exact h _ hh
  apply g
  by_contra ht
  rw [mem_support_iff] at he
  exact he (by simp [notMem_support_iff.mp hh,notMem_support_iff.mp ht])

lemma Box.mul (h : Box p n P) (g : Box p m Q) :
    Box p (n+m) (P*Q) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  obtain ⟨hu,hv⟩ := h _ ha
  obtain ⟨hw,hz⟩ := g _ hb
  refine ⟨?_,by rw [wt_add]; exact Nat.add_le_add hv hz⟩
  intro i hi
  rw [Finsupp.support_add_eq_union,mem_union] at hi
  exact hi.elim (hu i) (hw i)

lemma Box.pow (h : Box p n P) (r : ℕ) :
    Box p (n*r) (P^r) := by
  induction r with
  | zero => rw [pow_zero,mul_zero]; exact Box.one p
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma Box.sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (h : ∀ i ∈ s, Box p n (f i)) : Box p n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Box.zero p n
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))


lemma Box.neg (h : Box p n Q) : Box p n (-Q) := by
  simpa only [zero_sub] using (Box.zero p n).sub h

def Cost (p n : ℕ) (Q : MP k) : Prop := Box p (p*n) Q

lemma Cost.mono (h : Cost p n Q) (hn : n ≤ m) : Cost p m Q :=
  Box.mono h (Nat.mul_le_mul_left _ hn)

lemma Cost.zero (p n : ℕ) : Cost p n (0 : MP k) := Box.zero _ _

lemma Cost.one (p : ℕ) : Cost p 0 (1 : MP k) := by
  simpa only [Cost,mul_zero] using Box.one (k := k) p

lemma Cost.cast (p r : ℕ) : Cost p 0 (r : MP k) := by
  simpa only [Cost,map_natCast,mul_zero] using Box.const p (r:k)

lemma Cost.add (h : Cost p n P) (g : Cost p n Q) : Cost p n (P+Q) := Box.add h g

lemma Cost.sub (h : Cost p n P) (g : Cost p n Q) : Cost p n (P-Q) := Box.sub h g

lemma Cost.neg (h : Cost p n P) : Cost p n (-P) := Box.neg h

lemma Cost.mul (h : Cost p n P) (g : Cost p m Q) : Cost p (n+m) (P*Q) := by
  rw [Cost,mul_add]
  exact Box.mul h g

lemma Cost.pow (h : Cost p n P) (r : ℕ) : Cost p (n*r) (P^r) := by
  rw [Cost,← mul_assoc]
  exact Box.pow h _

lemma Cost.sum {ι : Type*} {s : Finset ι} {f : ι → MP k}
    (h : ∀ i ∈ s, Cost p n (f i)) : Cost p n (∑ i ∈ s, f i) := Box.sum h

lemma Cost.monomial_cancel {a b d : ℕ}
    (h : Cost p n (X j ^ a * P)) (hd : p^j * a = p*d) (hm : n ≤ d+b) :
    Cost p b P := by
  intro e he
  have hh : Finsupp.single j a + e ∈ (X j ^ a * P).support := by
    rw [mem_support_iff,X_pow_eq_monomial,coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp he
  obtain ⟨hu,hv⟩ := h _ hh
  rw [wt_add,slot_weight,hd] at hv
  refine ⟨?_,?_⟩
  · intro i hi
    exact hu i (by rw [Finsupp.support_add_eq_union]; exact mem_union_right _ hi)
  · have := Nat.mul_le_mul_left p hm
    rw [mul_add] at this
    omega

end ABCHeight.WittArc.Pent
