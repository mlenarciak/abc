import ABCHeight.Interpolation.Sampling

/-!
# Invertible linearization implies injectivity

This argument does not require derivatives or characteristic zero.
After a change of input variables and translation of the outputs, the
map has the identity as its lowest ordinary form. Thus the lowest
nonzero ordinary part of every polynomial survives.
-/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical Pointwise

variable {K : Type*} [CommRing K]

def Order (n : ℕ) (P : MP K) : Prop := ∀ d ∈ P.support, n ≤ ordinary d

namespace Order

variable {P Q : MP K} {n m : ℕ}

lemma zero (n : ℕ) : Order n (0 : MP K) := by simp [Order]
lemma trivial (P : MP K) : Order 0 P := fun _ _ => Nat.zero_le _

lemma weaken (h : Order n P) (h' : m ≤ n) : Order m P := fun e he => h'.trans (h e he)

lemma plus (h : Order n P) (h' : Order n Q) : Order n (P+Q) :=
  fun d hd => (mem_union.mp (support_add hd)).elim (h d) (h' d)

lemma times (h : Order n P) (h' : Order m Q) : Order (n+m) (P*Q) := by
  intro d hd
  obtain ⟨e,he,f,hf,rfl⟩ := mem_add.mp (support_mul P Q hd)
  rw [map_add]
  exact Nat.add_le_add (h e he) (h' f hf)

lemma const_mul (a : K) (h : Order n P) : Order n (C a * P) := by
  simpa only [zero_add] using (trivial (C a)).times h

lemma var (i : ℕ) : Order 1 (X i : MP K) :=
  fun _ hd => (Envelope.var (K:=K) (i+1) (fun _ => 1) (Nat.lt_succ_self _)).lower _ hd

lemma finite {ι : Type*} (s : Finset ι) (G : ι → MP K)
    (h : ∀ i ∈ s, Order n (G i)) : Order n (∑ i ∈ s, G i) := by
  intro d hd
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp (support_sum hd)
  exact h i hi d he

lemma vanish (h : Order n P) {d : Exp} (hd : ordinary d < n) : P.coeff d = 0 :=
  notMem_support_iff.mp (fun h' => hd.not_ge (h _ h'))

end Order

def Leading (n : ℕ) (P Q : MP K) := Order n Q ∧ Order (n+1) (P-Q)

namespace Leading

variable {P Q P' Q' : MP K} {n m : ℕ}

lemma self (h : Order n P) : Leading n P P := ⟨h,by rw [sub_self]; exact Order.zero _⟩

lemma lower (h : Leading n P Q) : Order n P := by
  have he := (h.2.weaken (Nat.le_succ n)).plus h.1
  rwa [sub_add_cancel] at he

lemma times (h : Leading n P Q) (h' : Leading m P' Q') :
    Leading (n+m) (P*P') (Q*Q') := by
  refine ⟨h.1.times h'.1,?_⟩
  rw [show P*P'-Q*Q' = (P-Q)*P' + Q*(P'-Q') by ring]
  exact Order.plus ((h.2.times h'.lower).weaken (by omega))
    ((h.1.times h'.2).weaken (by omega))

lemma pow (h : Leading 1 P Q) (i : ℕ) : Leading i (P^i) (Q^i) := by
  induction i with
  | zero => rw [pow_zero, pow_zero]; exact self (Order.trivial _)
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.times h

lemma prod {ι : Type*} (s : Finset ι) (F G : ι → MP K) (a : ι → ℕ)
    (h : ∀ i ∈ s, Leading (a i) (F i) (G i)) :
    Leading (∑ i ∈ s, a i) (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, prod_empty]; exact self (Order.trivial _)
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).times (ih fun j hj => h j (mem_insert_of_mem hj))

lemma term {F : ℕ → MP K} (h : ∀ i, Order 2 (F i - X i)) (e : Exp) (a : K) :
    Leading (ordinary e) (aeval F (monomial e a)) (monomial e a) := by
  rw [aeval_monomial]
  conv_rhs => rw [monomial_eq]
  rw [ordinary_sum, ← zero_add (∑ i ∈ e.support, e i)]
  refine (self (Order.trivial (C a))).times ?_
  exact prod e.support (fun i => (F i)^e i) (fun i => X i ^ e i) e
    (fun i _ => (show Leading 1 (F i) (X i) from ⟨Order.var _,h i⟩).pow _)

lemma survives {F : ℕ → MP K} (h : ∀ i, Order 2 (F i - X i)) {P : MP K} (hn : P ≠ 0) :
    aeval F P ≠ 0 := by
  obtain ⟨d,hd,hmin⟩ := exists_min_image P.support ordinary (support_nonempty.mpr hn)
  have he : Order (ordinary d + 1) (aeval F P - P) := by
    rw [P.as_sum]
    rw [map_sum, ← sum_sub_distrib]
    refine Order.finite _ _ fun e hs => ?_
    exact (term h e _).2.weaken (Nat.succ_le_succ (hmin _ hs))
  have hz := he.vanish (Nat.lt_succ_self _)
  intro h0
  rw [h0, zero_sub] at hz
  exact mem_support_iff.mp hd (by simpa using hz)

end Leading

lemma compose_eval (F G : ℕ → MP K) (P : MP K) :
    aeval F (aeval G P) = aeval (fun i => aeval F (G i)) P := by
  have h : (aeval F).comp (aeval G) = aeval (fun i => aeval F (G i)) := by
    refine algHom_ext fun i => ?_
    simp
  exact DFunLike.congr_fun h P

theorem linearization {F : ℕ → MP K} (A : ℕ → MP K) (c : ℕ → K)
    (h : ∀ i, Order 2 (aeval A (F i) - C (c i) - X i))
    {P : MP K} (hn : P ≠ 0) : aeval F P ≠ 0 := by
  let G (i : ℕ) := X i + C (c i)
  let H (i : ℕ) := aeval A (F i) - C (c i)
  have hG : aeval G P ≠ 0 := by
    let J (i : ℕ) := X i - C (c i)
    have hJ : aeval J (aeval G P) ≠ 0 := by
      rw [compose_eval]
      refine Leading.survives ?_ hn
      intro i
      simpa [G,J] using (Order.zero (K:=K) 2)
    exact fun he => hJ (by rw [he, map_zero])
  have hh := Leading.survives (F:=H) h hG
  rw [compose_eval] at hh
  have he : (fun i => aeval H (G i)) = (fun i => aeval A (F i)) := by
    funext i
    simp [G,H]
  rw [he, ← compose_eval] at hh
  exact fun he => hh (by rw [he, map_zero])

end ABCHeight.Interpolation
