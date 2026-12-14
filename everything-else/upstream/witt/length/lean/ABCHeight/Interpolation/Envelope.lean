import ABCHeight.Interpolation.DiagonalPolynomial

/-!
# Substitution with upper and lower bounds on support weights
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical Pointwise

variable {K : Type*} [CommRing K]

structure Envelope (k : ℕ) (w : ℕ → ℕ) (l u : ℕ) (P : MP K) : Prop where
  uses : Uses k P
  lower : ∀ d ∈ P.support, l ≤ Finsupp.weight w d
  upper : ∀ d ∈ P.support, Finsupp.weight w d ≤ u

namespace Envelope

variable {k l u l' u' : ℕ} {w : ℕ → ℕ} {P Q : MP K}

lemma weaken (h : Envelope k w l u P) (lo : l' ≤ l) (hi : u ≤ u') :
    Envelope k w l' u' P :=
  ⟨h.uses, fun d hd => lo.trans (h.lower d hd), fun d hd => (h.upper d hd).trans hi⟩

lemma constant (k : ℕ) (w : ℕ → ℕ) (a : K) :
    Envelope k w 0 0 (C a) := by
  have he (d : Exp) (hd : d ∈ (C a : MP K).support) : d = 0 := by
    rw [support_C] at hd
    split at hd
    · simp at hd
    · exact mem_singleton.mp hd
  refine ⟨?_, fun _ _ => Nat.zero_le _, ?_⟩
  · intro d hd
    simp [he d hd]
  · intro d hd
    simp [he d hd]

lemma one (k : ℕ) (w : ℕ → ℕ) : Envelope k w 0 0 (1 : MP K) := by
  simpa only [map_one] using constant k w (1 : K)

lemma var (k : ℕ) (w : ℕ → ℕ) {i : ℕ} (hi : i < k) :
    Envelope k w (w i) (w i) (X i : MP K) := by
  have he (d : Exp) (hd : d ∈ (X i : MP K).support) : d = Finsupp.single i 1 := by
    rw [mem_support_iff, ← pow_one (X i), coeff_X_pow] at hd
    by_contra h
    simp [Ne.symm h] at hd
  constructor
  · intro d hd
    simpa [he d hd] using hi
  · intro d hd
    rw [he d hd, Finsupp.weight_single, one_smul]
  · intro d hd
    rw [he d hd, Finsupp.weight_single, one_smul]

lemma add (hp : Envelope k w l u P) (hq : Envelope k w l u Q) :
    Envelope k w l u (P+Q) := by
  constructor
  · intro d hd
    exact (mem_union.mp (support_add hd)).elim (hp.uses d) (hq.uses d)
  · intro d hd
    exact (mem_union.mp (support_add hd)).elim (hp.lower d) (hq.lower d)
  · intro d hd
    exact (mem_union.mp (support_add hd)).elim (hp.upper d) (hq.upper d)

lemma sum {ι : Type*} (s : Finset ι) (f : ι → MP K)
    (h : ∀ i ∈ s, Envelope k w l u (f i)) :
    Envelope k w l u (∑ i ∈ s, f i) := by
  constructor
  · intro d hd
    obtain ⟨i,hi,hd'⟩ := mem_biUnion.mp (support_sum hd)
    exact (h i hi).uses d hd'
  · intro d hd
    obtain ⟨i,hi,hd'⟩ := mem_biUnion.mp (support_sum hd)
    exact (h i hi).lower d hd'
  · intro d hd
    obtain ⟨i,hi,hd'⟩ := mem_biUnion.mp (support_sum hd)
    exact (h i hi).upper d hd'

lemma mul (hp : Envelope k w l u P) (hq : Envelope k w l' u' Q) :
    Envelope k w (l+l') (u+u') (P*Q) := by
  constructor
  · intro d hd
    obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp (support_mul P Q hd)
    exact (Finsupp.support_add).trans (union_subset (hp.uses e he) (hq.uses f hf))
  · intro d hd
    obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp (support_mul P Q hd)
    rw [map_add]
    exact Nat.add_le_add (hp.lower e he) (hq.lower f hf)
  · intro d hd
    obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp (support_mul P Q hd)
    rw [map_add]
    exact Nat.add_le_add (hp.upper e he) (hq.upper f hf)

lemma pow (hp : Envelope k w l u P) (n : ℕ) :
    Envelope k w (n*l) (n*u) (P^n) := by
  induction n with
  | zero => simpa only [pow_zero, zero_mul] using one (K:=K) k w
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul hp

lemma prod {ι : Type*} (s : Finset ι) (f : ι → MP K) (L U : ι → ℕ)
    (h : ∀ i ∈ s, Envelope k w (L i) (U i) (f i)) :
    Envelope k w (∑ i ∈ s, L i) (∑ i ∈ s, U i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty, prod_empty] using one (K:=K) k w
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

lemma eval_term {r : ℕ} (d : Exp) (hd : d.support ⊆ range r) (a : K)
    (F : ℕ → MP K) (L U : ℕ → ℕ)
    (h : ∀ i < r, Envelope k w (L i) (U i) (F i)) :
    Envelope k w (Finsupp.weight L d) (Finsupp.weight U d)
      (aeval F (monomial d a)) := by
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.weight_apply]
  have hprod := prod d.support (fun i => (F i)^d i)
    (fun i => d i * L i) (fun i => d i * U i)
    (fun i hi => (h i (mem_range.mp (hd hi))).pow (d i))
  have hm := (constant k w a).mul hprod
  rw [zero_add, zero_add] at hm
  exact hm

lemma eval {r : ℕ} (P : MP K) (hs : Uses r P)
    (F : ℕ → MP K) (L U : ℕ → ℕ)
    (h : ∀ i < r, Envelope k w (L i) (U i) (F i))
    (hl : ∀ d ∈ P.support, l ≤ Finsupp.weight L d)
    (hu : ∀ d ∈ P.support, Finsupp.weight U d ≤ u) :
    Envelope k w l u (aeval F P) := by
  conv => pattern P; rw [P.as_sum]
  rw [map_sum]
  refine sum P.support _ fun d hd => ?_
  exact (eval_term d (hs d hd) (P.coeff d) F L U h).weaken (hl d hd) (hu d hd)

lemma eval_witness {r : ℕ} (P : MP K) (hs : Uses r P)
    (F : ℕ → MP K) (L U : ℕ → ℕ)
    (h : ∀ i < r, Envelope k w (L i) (U i) (F i))
    {d : Exp} (hd : d ∈ (aeval F P).support) :
    d.support ⊆ range k ∧ ∃ e ∈ P.support,
      Finsupp.weight L e ≤ Finsupp.weight w d ∧ Finsupp.weight w d ≤ Finsupp.weight U e := by
  conv at hd => pattern P; rw [P.as_sum]
  rw [map_sum] at hd
  obtain ⟨e, he, hd'⟩ := mem_biUnion.mp (support_sum hd)
  have heval := eval_term e (hs e he) (P.coeff e) F L U h
  exact ⟨heval.uses d hd', e, he, heval.lower d hd', heval.upper d hd'⟩

end Envelope
end ABCHeight.Interpolation
