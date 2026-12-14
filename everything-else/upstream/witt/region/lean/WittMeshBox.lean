import WittFlagStrip
import WittMeshLaw
import WittLowerSlots

/-! # Products and sums with both slot support and degree control -/

noncomputable section
namespace ABCHeight.WittArc.Mesh

open Finset MvPolynomial
open scoped Pointwise

variable {p n m j L : ℕ} {k : Type*} [Field k] {P Q : MP k}

def Box (L p n : ℕ) (Q : MP k) : Prop :=
  ∀ e ∈ Q.support, Fits L e ∧ wt p e ≤ n

lemma Box.mono (h : Box L p n Q) (hn : n ≤ m) : Box L p m Q :=
  fun _ he => ⟨(h _ he).1,(h _ he).2.trans hn⟩

lemma Box.const (p : ℕ) (c : k) : Box L p 0 (C c) := by
  classical
  intro e he
  rw [support_C] at he
  split at he
  · exact (notMem_empty e he).elim
  · rw [mem_singleton.mp he]
    simp [Fits,wt]

lemma Box.one (p : ℕ) : Box L p 0 (1 : MP k) := by simpa using Box.const p (1:k)
lemma Box.zero (p n : ℕ) : Box L p n (0 : MP k) := by simp [Box]

lemma Box.var (p : ℕ) (hj : j < L) : Box L p (p^j) (X j : MP k) := by
  intro e he
  rw [support_X,mem_singleton] at he
  subst e
  constructor
  · intro i hi
    have := mem_singleton.mp (Finsupp.support_single_subset hi)
    omega
  · rw [slot_weight,mul_one]

lemma Box.add (h : Box L p n P) (g : Box L p n Q) :
    Box L p n (P+Q) := by
  intro e he
  exact (mem_union.mp (support_add he)).elim (h e) (g e)

lemma Box.sub (h : Box L p n P) (g : Box L p n Q) :
    Box L p n (P-Q) := by
  intro e he
  by_cases hh : e ∈ P.support
  · exact h _ hh
  apply g
  by_contra ht
  rw [mem_support_iff] at he
  exact he (by simp [notMem_support_iff.mp hh,notMem_support_iff.mp ht])

lemma Box.mul (h : Box L p n P) (g : Box L p m Q) :
    Box L p (n+m) (P*Q) := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  obtain ⟨hu,hv⟩ := h _ ha
  obtain ⟨hw,hz⟩ := g _ hb
  refine ⟨?_,by rw [wt_add]; exact Nat.add_le_add hv hz⟩
  intro i hi
  rw [Finsupp.support_add_eq_union,mem_union] at hi
  exact hi.elim (hu i) (hw i)

lemma Box.pow (h : Box L p n P) (r : ℕ) :
    Box L p (n*r) (P^r) := by
  induction r with
  | zero => rw [pow_zero,mul_zero]; exact Box.one p
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

end ABCHeight.WittArc.Mesh
