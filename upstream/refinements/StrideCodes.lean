module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   Changes implement a sign split and homogeneity-stride encoding for violations.
   The cited upstream modules remain unchanged. -/

public import GeometricBudget
public import OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Encoding
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight)

variable {s p D : ℕ} {ε L : ℝ}

/-- A common finite cutoff over the whole energy box. -/
@[expose] public def cap (p s D : ℕ) (E : ℝ) :=
  ∑ x ∈ Iic (box s D), ⌊(weight (xWt p) x - D/2) / (11/125 * E)⌋₊

def codes (E x : ℝ) : Finset ((_ : ℕ) × ℕ) :=
  if x ≤ 0 then
    ({1} : Finset ℕ).sigma fun _ => Ioc 0 ⌊max (-x-E) 0⌋₊
  else
    (Icc 2 ⌊x / (11/125 * E)⌋₊).sigma fun e =>
      Ioc 0 ⌊max (x-11/125*E*e) 0 / e⌋₊

lemma codes_card {E x : ℝ} {J : ℕ} (hj : ⌊x/(11/125*E)⌋₊ ≤ J) :
    ((codes E x).card:ℝ) ≤ cost J E x := by
  unfold codes cost
  split
  · rw [card_sigma, sum_singleton, Nat.card_Ioc, Nat.sub_zero]
    exact (Nat.floor_le (le_max_right ..)).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => div_nonneg (le_max_right ..) (Nat.cast_nonneg _)))
  rw [card_sigma, Nat.cast_sum]
  simp only [Nat.card_Ioc, Nat.sub_zero]
  apply le_trans _ (le_add_of_nonneg_left (le_max_right ..))
  refine le_trans (b := ∑ e ∈ Icc 2 ⌊x / (11/125 * E)⌋₊,
      max (x-11/125*E*e) 0 / e) ?_ ?_
  · exact sum_le_sum (fun _ _ => Nat.floor_le (div_nonneg (le_max_right ..) (Nat.cast_nonneg _)))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hj)
    (fun _ _ _ => div_nonneg (le_max_right ..) (Nat.cast_nonneg _))

@[expose] public section

def goalWt (ε D : ℝ) := (1/2 - 1001/1000*ε) * D

def goalBase (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - 109/100*ε*e) * D

structure Bad [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < goalWt ε D
    else e * goalWt ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < goalBase ε D e

end

variable [NeZero s] {e : ℕ} {m m' : Exps s}

def ticket (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0,0) else (⌊goalBase ε D e⌋₊ - m (0,0)) / e) + 1

lemma floor_ge (h : Bad p ε D L e m) (he : e ≠ 1) :
    m (0,0) ≤ ⌊goalBase ε D e⌋₊ :=
  Nat.le_floor ((ite_eq_right he ▸ h.issue).2.le)

lemma stride {i j i' j' b : ℕ} (he : 0 < e) (hi : i ≤ b) (hi' : i' ≤ b)
    (hw : i + j * e = i' + j' * e)
    (hc : (b - i)/e = (b - i')/e) : i = i' := by
  have h₁ := Nat.mul_div_le (b-i) e
  have h₂ := Nat.mul_div_le (b-i') e
  have h₃ := Nat.lt_mul_div_succ (b-i) he
  have h₄ := Nat.lt_mul_div_succ (b-i') he
  rw [hc] at h₁ h₃
  rw [mul_add, mul_one] at h₃ h₄
  have hsub : i < i' + e := by omega
  have hsub' : i' < i + e := by omega
  rcases lt_trichotomy j j' with h|h|h
  · have := Nat.mul_le_mul_right e (show j + 1 ≤ j' by omega)
    rw [add_mul, one_mul] at this
    omega
  · rw [h] at hw
    omega
  · have := Nat.mul_le_mul_right e (show j' + 1 ≤ j by omega)
    rw [add_mul, one_mul] at this
    omega

lemma ticket_inj (h : Bad p ε D L e m) (h' : Bad p ε D L e m')
    (ht : tailPart m = tailPart m') (heq : ticket ε D e m = ticket ε D e m') :
    m = m' := by
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, add_assoc, add_assoc] at hw
  have hh : m (0,0) + m (1,0) * e = m' (0,0) + m' (1,0) * e := by
    exact_mod_cast add_left_cancel hw
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [ticket, he] using heq
    · exact stride h.pos (floor_ge h he) (floor_ge h' he) hh (by simpa [ticket, he] using heq)
  rw [h0] at hh
  have h1 := Nat.eq_of_mul_eq_mul_right h.pos (Nat.add_left_cancel hh)
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]



lemma ticket_mem (hbig : 10000 ≤ ε * D) (h : Bad p ε D L e m) :
    ⟨e, ticket ε D e m⟩ ∈ codes (ε * D) (weight (xWt p) (tailPart m) - D/2) := by
  let x := weight (xWt p) (tailPart m) - D/2
  have hi := h.issue
  rw [weight_x] at hi
  have hE : 0 < ε * D := by linarith only [hbig]
  have hk : 0 < ticket ε D e m := Nat.succ_pos _
  split at hi
  · rename_i he
    subst e
    unfold goalWt at hi
    have hu : (ticket ε D 1 m : ℝ) ≤ -x - (ε * D) := by
      simp only [ticket, ite_true, Nat.cast_add, Nat.cast_one, x]
      linarith only [hi, hbig]
    have hx : x ≤ 0 := by
      linarith only [hu, hbig, Nat.cast_nonneg (α:=ℝ) (ticket ε D 1 m)]
    rw [codes, ite_eq_left hx]
    refine mem_sigma.mpr ⟨mem_singleton_self _, mem_Ioc.mpr ⟨hk, Nat.le_floor ?_⟩⟩
    exact hu.trans (le_max_left ..)
  · rename_i he
    have he2 : 2 ≤ e := by have := h.pos; omega
    have he' : (0:ℝ) < e := Nat.cast_pos.mpr h.pos
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hdiv : (e:ℝ) * ticket ε D e m ≤
        ⌊goalBase ε D e⌋₊ - (m (0,0):ℝ) + e := by
      rw [← Nat.cast_sub (floor_ge h he)]
      simp only [ticket, ite_eq_right he, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact add_le_add (by exact_mod_cast Nat.mul_div_le (⌊goalBase ε D e⌋₊ - m (0,0)) e)
        le_rfl
    have hxw := hi.1
    unfold goalWt at hxw
    have hu : (e:ℝ) * ticket ε D e m ≤ x - 11/125 * (ε*D) * e := by
      unfold x
      unfold goalBase at hf hdiv
      linarith only [hf, hdiv, hxw, he', mul_le_mul_of_nonneg_right hbig he'.le]
    have hpos : 0 < x := by
      have h' : 0 < (e:ℝ) * ticket ε D e m := mul_pos he' (Nat.cast_pos.mpr hk)
      linarith only [hu, h', mul_pos hE he']
    rw [codes, ite_eq_right (not_le_of_gt hpos)]
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨he2, Nat.le_floor
      ((le_div_iff₀ (by positivity)).mpr ?_)⟩,
      mem_Ioc.mpr ⟨hk, Nat.le_floor ?_⟩⟩
    · change _ ≤ x
      linarith only [hu, mul_nonneg he'.le (Nat.cast_nonneg (α:=ℝ) (ticket ε D e m))]
    · rw [le_div_iff₀ he', mul_comm]
      exact hu.trans (le_max_left ..)

public theorem violations (hp : 0 < p) (hb : Budget p s D ε 0 L (D/2)) (hbig : 10000 ≤ ε * D) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Bad p ε D L e m ↔ (e, m) ∈ B) ∧
      (B.card:ℝ) ≤ ∑ x ∈ grid p s D L, cost (cap p s D (ε*D)) (ε*D) (weight (xWt p) x - D/2) := by
  let S := {q : ℕ × Exps s | Bad p ε D L q.1 q.2}
  let pool := (grid p s D L).sigma fun x => codes (ε*D) (weight (xWt p) x - D/2)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × ((_ : ℕ) × ℕ) :=
    ⟨tailPart q.2, q.1, ticket ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S pool := by
    rintro ⟨e, m⟩ (h : Bad p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le, ticket_mem hbig h⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e, m⟩ (h : Bad p ε D L e m) ⟨e', m'⟩ (h' : Bad p ε D L e' m') heq
    simp only [enc, Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨ht, rfl, hmark⟩ := heq
    rw [ticket_inj h h' ht hmark]
  have hf : S.Finite := pool.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset, fun e m => by simp [S], ?_⟩
  have hc : hf.toFinset.card ≤ pool.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  refine le_trans (Nat.cast_le.mpr hc) ?_
  unfold pool
  rw [card_sigma, Nat.cast_sum]
  refine sum_le_sum fun x hx => codes_card ?_
  exact single_le_sum (f:=fun y => ⌊(weight (xWt p) y - D/2) / (11/125 * (ε*D))⌋₊)
    (fun _ _ => Nat.zero_le _) (mem_filter.mp hx).1

end OAI.NumberTheory.ABC.Count.Sharp
