module

/- Adapted from the coefficient encoding in OpenAI's openai/math,
   revision 0a7d702, Apache-2.0. All three directions use the same
   higher-order price, with the exponent-one cost paid separately. -/

public import AsymTicketBudget
public import OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Encoding
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Asym

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Finset
open Finsupp (weight)

variable {s p D : ℕ} {R u m L : ℝ} {i : Fin 3}

@[expose] public section

def cap (p s D : ℕ) (E : ℝ) :=
  ∑ x ∈ Iic (box s D), ⌊weight (xWt p) x / (E/2)⌋₊

def first (i : Fin 3) (u D : ℝ) :=
  (if i=2 then 1/4 else 1/2-u)*D

def base (i : Fin 3) (u D : ℝ) (e : ℕ) :=
  (if i=2 then ((e:ℝ)-1)/16 else (1/2-2*u)*e-1)*D

structure Bad [NeZero s] (i : Fin 3) (p : ℕ) (u D L : ℝ) (e : ℕ) (a : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) a = e * D
  energy_le : weight (energy p) a ≤ L
  issue :
    if e = 1 then weight (xWt p) a < first i u D
    else e * first i u D ≤ weight (xWt p) a ∧ (a (0,0):ℝ) < base i u D e

end

private def fee (i : Fin 3) (D E x : ℝ) (n : ℕ) :=
  (if n=0 then (if i=2 then put D x else D/2-E/2-x) else 0) +
  max (x-(strike D n+n*(E/2))) 0

private def codes (i : Fin 3) (J : ℕ) (D E x : ℝ) : Finset ((_ : ℕ) × ℕ) :=
  (range (J+1)).sigma fun n => Ioc 0 ⌊fee i D E x n⌋₊

private lemma codes_card (h : Params s p D R (u*D) m) (i : Fin 3) (x : ℝ) (J : ℕ) :
    ((codes i J D (u*D) x).card:ℝ) ≤ cost i J D (u*D) x := by
  have hn (n : ℕ) : 0 ≤ fee i D (u*D) x n := by
    unfold fee
    split
    · rename_i e
      subst n
      simp only [show strike D 0 = 3*D/7 by simp [strike],Nat.cast_zero,zero_mul,add_zero]
      split
      · exact add_nonneg (le_max_right ..) (le_max_right ..)
      · linarith only [h.ratio,h.Epos,le_max_left (x-3*D/7) (0:ℝ)]
    · exact add_nonneg le_rfl (le_max_right ..)
  rw [codes,card_sigma,Nat.cast_sum]
  simp only [Nat.card_Ioc,Nat.sub_zero]
  refine le_trans (sum_le_sum fun n _ => Nat.floor_le (hn n)) ?_
  unfold fee cost series
  rw [sum_add_distrib]
  simp

private lemma first_bound (h : Params s p D R (u*D) m) (i : Fin 3) (x : ℝ) :
    first i u D - x + 1 ≤ fee i D (u*D) x 0 := by
  simp only [first,fee,ite_true,show strike D 0 = 3*D/7 by simp [strike],Nat.cast_zero,zero_mul,add_zero]
  split
  · unfold put
    linarith only [le_max_left (D/4+1-x) (0:ℝ),le_max_right (x-3*D/7) (0:ℝ)]
  · linarith only [h.hE,le_max_right (x-3*D/7) (0:ℝ)]

private lemma higher_bound (h : Params s p D R (u*D) m) (i : Fin 3) (e : ℕ)
    (he : 2 ≤ e) :
    strike D (e-1)+((e-1:ℕ):ℝ)*(u*D/2)+1 ≤ e * first i u D - base i u D e := by
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  rw [Nat.cast_sub (by omega : 1 ≤ e),Nat.cast_one,first,base]
  unfold strike
  have hd := mul_le_mul_of_nonneg_right h.ratio (Nat.cast_nonneg (α:=ℝ) e)
  have hee := mul_le_mul_of_nonneg_left he' h.Epos.le
  split
  · have hge := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) D)
    split <;> linarith only [h.hE,h.ratio,hd,hee,hge]
  · rename_i hne
    have h₃ : (3:ℝ) ≤ e := by exact_mod_cast (show 3 ≤ e by omega)
    have hge := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) D)
    split <;> linarith only [h.hE,h.ratio,hd,hee,hge]

variable [NeZero s] {e : ℕ} {a a' : Exps s}

private def ticket (i : Fin 3) (u : ℝ) (D e : ℕ) (a : Exps s) : ℕ :=
  (if e=1 then a (0,0) else ⌊base i u D e⌋₊ - a (0,0)) + 1

private lemma floor_ge (h : Bad i p u D L e a) (he : e ≠ 1) :
    a (0,0) ≤ ⌊base i u D e⌋₊ :=
  Nat.le_floor ((ite_eq_right he ▸ h.issue).2.le)

private lemma ticket_inj (h : Bad i p u D L e a) (h' : Bad i p u D L e a')
    (ht : tailPart a = tailPart a') (heq : ticket i u D e a = ticket i u D e a') :
    a = a' := by
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow a,weight_pow a',ht,add_assoc,add_assoc] at hw
  have hh : a (0,0)+a (1,0)*e = a' (0,0)+a' (1,0)*e := by
    exact_mod_cast add_left_cancel hw
  have h0 : a (0,0) = a' (0,0) := by
    by_cases he : e = 1
    · simpa [ticket,he] using heq
    have hu := floor_ge h he
    have hv := floor_ge h' he
    simp only [ticket,ite_eq_right he] at heq
    omega
  rw [h0] at hh
  have h1 := Nat.eq_of_mul_eq_mul_right h.pos (Nat.add_left_cancel hh)
  nth_rw 1 [← reconstruct a,← reconstruct a']
  rw [ht,h0,h1]

private lemma ticket_mem (h : Params s p D R (u*D) m)
    (ha : Bad i p u D L e a) {J : ℕ}
    (hj : ⌊weight (xWt p) (tailPart a)/(u*D/2)⌋₊ ≤ J) :
    ⟨e-1,ticket i u D e a⟩ ∈
      codes i J D (u*D)
        (weight (xWt p) (tailPart a)) := by
  let x := weight (xWt p) (tailPart a)
  have hi := ha.issue
  rw [weight_x] at hi
  have hk : 0 < ticket i u D e a := Nat.succ_pos _
  split at hi
  · rename_i he
    subst e
    refine mem_sigma.mpr ⟨mem_range.mpr (by simp),mem_Ioc.mpr ⟨hk,Nat.le_floor ?_⟩⟩
    simp only [ticket,ite_true,Nat.cast_add,Nat.cast_one,Nat.sub_self]
    exact le_trans (by linarith only [hi]) (first_bound h i x)
  · rename_i he
    have he2 : 2 ≤ e := by have := ha.pos; omega
    have hdiv : (ticket i u D e a : ℝ) ≤ x - (strike D (e-1)+((e-1:ℕ):ℝ)*(u*D/2)) := by
      have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
      simp only [ticket,ite_eq_right he,Nat.cast_add,Nat.cast_one,Nat.cast_sub (floor_ge ha he)]
      unfold x
      linarith only [hf,hi.1,higher_bound h i e he2]
    refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (le_trans (Nat.le_floor ?_) hj)),
      mem_Ioc.mpr ⟨hk,Nat.le_floor ?_⟩⟩
    · rw [le_div_iff₀ (half_pos h.Epos)]
      change _ ≤ x
      have hb : 0 ≤ strike D (e-1) := by unfold strike; split <;> positivity
      linarith only [hdiv,hb,Nat.cast_nonneg (α:=ℝ) (ticket i u D e a),
        Nat.cast_nonneg (α:=ℝ) D]
    · rw [fee,ite_eq_right (by omega : e-1 ≠ 0),zero_add]
      exact hdiv.trans (le_max_left ..)


/-- The two-axis and single-axis ticket bounds use one common finite cap. -/
public theorem violations (hp : 0 < p) (h : Params s p D R (u*D) m)
    (hb : Budget p s D u 0 L (D/2)) (i : Fin 3) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e a, Bad i p u D L e a ↔ (e,a) ∈ B) ∧
      (B.card:ℝ) ≤ ∑ x ∈ grid p s D L, cost i (cap p s D (u*D)) D (u*D)
        (weight (xWt p) x) := by
  let S := {q : ℕ × Exps s | Bad i p u D L q.1 q.2}
  let J := cap p s D (u*D)
  let pool := (grid p s D L).sigma fun x => codes i J D (u*D) (weight (xWt p) x)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × ((_ : ℕ) × ℕ) :=
    ⟨tailPart q.2,q.1-1,ticket i u D q.1 q.2⟩
  have henc : Set.MapsTo enc S pool := by
    rintro ⟨e,a⟩ (ha : Bad i p u D L e a)
    have ht := tail_in_grid hp hb ha.energy_le
    refine mem_sigma.mpr ⟨ht,ticket_mem h ha ?_⟩
    exact single_le_sum (f:=fun y => ⌊weight (xWt p) y/(u*D/2)⌋₊)
      (fun _ _ => Nat.zero_le _) (mem_filter.mp ht).1
  have hinj : Set.InjOn enc S := by
    rintro ⟨e,a⟩ (ha : Bad i p u D L e a) ⟨e',a'⟩ (ha' : Bad i p u D L e' a') heq
    simp only [enc,Sigma.mk.injEq,heq_eq_eq] at heq
    obtain ⟨ht,he,hmark⟩ := heq
    have he' : e=e' := by have := ha.pos; have := ha'.pos; omega
    subst e'
    rw [ticket_inj ha ha' ht hmark]
  have hf : S.Finite := pool.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset,fun e a => by simp [S],?_⟩
  have hc : hf.toFinset.card ≤ pool.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  refine le_trans (Nat.cast_le.mpr hc) ?_
  unfold pool
  rw [card_sigma,Nat.cast_sum]
  exact sum_le_sum fun _ _ => codes_card h i _ _

end ABCHeight.Asym
