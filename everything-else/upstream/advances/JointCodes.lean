module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   Changes implement a sign split and homogeneity-stride encoding for violations.
   The cited upstream modules remain unchanged. -/

public import JointBudget
public import OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Encoding
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Finset
open Finsupp (weight)

variable {s p D : ℕ} {ε L : ℝ}

/-- A common finite cutoff over the whole energy box, padded to retain the first sixteen clips. -/
@[expose] public def cap (p s D : ℕ) (E : ℝ) :=
  max 17 (∑ x ∈ Iic (box s D), ⌊(weight (xWt p) x - D/2 + 1280/1000*E) / (190/1000 * E)⌋₊)

def codes (E x z : ℝ) : Finset ((_ : ℕ) × ℕ) :=
  (insert 1 (Icc 2 ⌊(x+1280/1000*E) / (190/1000 * E)⌋₊)).sigma fun e =>
    Ioc 0 (if e = 1 then ⌊max (min (-x-108998/100000*E) (-z)) 0 + 1⌋₊
      else ⌊min (max (x+1280/1000*E-190/1000*E*e) 0 / e) (max (1.09*E-(z-x)) 0)⌋₊)

lemma codes_card {E x z : ℝ} {J : ℕ} (hj : ⌊(x+1280/1000*E)/(190/1000*E)⌋₊ ≤ J) :
    ((codes E x z).card:ℝ) ≤ cost J E x z := by
  unfold codes cost
  rw [card_sigma, Nat.cast_sum, sum_insert (by simp)]
  simp only [Nat.card_Ioc, Nat.sub_zero, ite_true]
  apply add_le_add (Nat.floor_le (add_nonneg (le_max_right ..) zero_le_one))
  refine le_trans (b := ∑ e ∈ Icc 2 ⌊(x+1280/1000*E) / (190/1000 * E)⌋₊,
      min (max (x+1280/1000*E-190/1000*E*e) 0 / e) (max (1.09*E-(z-x)) 0)) ?_ ?_
  · refine sum_le_sum fun e he => ?_
    rw [ite_eq_right (by have := (mem_Icc.mp he).1; omega)]
    exact Nat.floor_le (le_min (div_nonneg (le_max_right ..) (Nat.cast_nonneg _)) (le_max_right ..))
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hj)
    (fun _ _ _ => le_min (div_nonneg (le_max_right ..) (Nat.cast_nonneg _)) (le_max_right ..))

@[expose] public section

def goalWt (ε D : ℝ) := (1/2 - 108999/100000*ε) * D

def goalBase (ε D : ℝ) (e : ℕ) := (((e:ℝ) - 1)/2 - 1280/1000*ε*(e-1:ℝ)) * D

structure Bad [NeZero s] (p : ℕ) (ε D L : ℝ) (e : ℕ) (m : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) m = e * D
  energy_le : weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < goalWt ε D
    else e * goalWt ε D ≤ weight (xWt p) m ∧ (m (0, 0) : ℝ) < goalBase ε D e

end

variable [NeZero s] {e : ℕ} {m m' : Exps s}

def anchor (p : ℕ) (ε : ℝ) (D e : ℕ) (x : Exps s) :=
  e * goalWt ε D - weight (xWt p) x

def ticket (p : ℕ) (ε : ℝ) (D e : ℕ) (m : Exps s) : ℕ :=
  (if e = 1 then m (0,0) else ⌊((m (0,0):ℝ) - anchor p ε D e (tailPart m))/e⌋₊) + 1

lemma anchor_le (h : Bad p ε D L e m) (he : e ≠ 1) :
    anchor p ε D e (tailPart m) ≤ m (0,0) := by
  have hh := (ite_eq_right he ▸ h.issue).1
  rw [weight_x] at hh
  unfold anchor
  linarith only [hh]

lemma stride {i j i' j' : ℕ} {a : ℝ} (he : 0 < e) (hi : a ≤ i) (hi' : a ≤ i')
    (hw : i + j * e = i' + j' * e)
    (hc : ⌊((i:ℝ)-a)/e⌋₊ = ⌊((i':ℝ)-a)/e⌋₊) : i = i' := by
  have hdiv {u v : ℕ} (hv : a ≤ v) (hh : ⌊((u:ℝ)-a)/e⌋₊ = ⌊((v:ℝ)-a)/e⌋₊) :
      u < v + e := by
    have he' : (0:ℝ) < e := Nat.cast_pos.mpr he
    have h₁ := Nat.lt_floor_add_one (((u:ℝ)-a)/e)
    have h₂ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hv) he'.le)
    rw [hh,div_lt_iff₀ he'] at h₁
    rw [le_div_iff₀ he'] at h₂
    exact_mod_cast (show (u:ℝ) < v+e by linarith only [h₁,h₂])
  have hsub := hdiv hi' hc
  have hsub' := hdiv hi hc.symm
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
    (ht : tailPart m = tailPart m') (heq : ticket p ε D e m = ticket p ε D e m') :
    m = m' := by
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m, weight_pow m', ht, add_assoc, add_assoc] at hw
  have hh : m (0,0) + m (1,0) * e = m' (0,0) + m' (1,0) * e := by
    exact_mod_cast add_left_cancel hw
  have h0 : m (0, 0) = m' (0, 0) := by
    by_cases he : e = 1
    · simpa [ticket, he] using heq
    · have h₁ := anchor_le h he
      simp only [ticket, ite_eq_right he,ht, Nat.add_right_cancel_iff] at heq
      rw [ht] at h₁
      exact stride h.pos h₁ (anchor_le h' he) hh heq
  rw [h0] at hh
  have h1 := Nat.eq_of_mul_eq_mul_right h.pos (Nat.add_left_cancel hh)
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht, h0, h1]

omit [NeZero s] in
lemma wt_split (x : Exps s) : weight (powWt p e) x =
    weight (xWt p) x + e * (weight (wt p) x - weight (xWt p) x) := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_fintype _ _ (by simp),Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp),← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.1 = 0 <;> simp [powWt,xWt,hi]
  ring

lemma ticket_mem (hbig : 100000 ≤ ε * D) (h : Bad p ε D L e m) :
    ⟨e, ticket p ε D e m⟩ ∈ codes (ε * D) (weight (xWt p) (tailPart m) - D/2)
      (weight (wt p) (tailPart m) - D) := by
  let x := weight (xWt p) (tailPart m) - D/2
  have hi := h.issue
  rw [weight_x] at hi
  have hE : 0 < ε * D := by linarith only [hbig]
  have hk : 0 < ticket p ε D e m := Nat.succ_pos _
  split at hi
  · rename_i he
    subst e
    unfold goalWt at hi
    have hu : (ticket p ε D 1 m : ℝ) ≤ -x - 108998/100000 * (ε * D) := by
      simp only [ticket, ite_true, Nat.cast_add, Nat.cast_one, x]
      linarith only [hi, hbig]
    rw [codes]
    refine mem_sigma.mpr ⟨mem_insert_self .., ?_⟩
    rw [ite_eq_left rfl]
    have hw := h.exactWeight
    rw [weight_pow m,show @powWt s p 1 = wt p by ext;simp [powWt]] at hw
    rw [Nat.cast_one,one_mul,mul_one] at hw
    have hu' : (ticket p ε D 1 m : ℝ) ≤ -(weight (wt p) (tailPart m) - D) + 1 := by
      simp only [ticket, ite_true, Nat.cast_add, Nat.cast_one]
      linarith only [hw, Nat.cast_nonneg (α:=ℝ) (m (1,0))]
    refine mem_Ioc.mpr ⟨hk,Nat.le_floor ?_⟩
    rw [← sub_le_iff_le_add]
    exact (le_min (by linarith only [hu] : (ticket p ε D 1 m : ℝ) - 1 ≤ -x-108998/100000*(ε*D))
      (sub_le_iff_le_add.mpr hu')).trans (le_max_left ..)
  · rename_i he
    have he2 : 2 ≤ e := by have := h.pos; omega
    have he' : (0:ℝ) < e := Nat.cast_pos.mpr h.pos
    have hf := Nat.floor_le (div_nonneg (sub_nonneg.mpr (anchor_le h he)) he'.le)
    have hdiv : (e:ℝ) * ticket p ε D e m ≤
        (m (0,0):ℝ) - anchor p ε D e (tailPart m) + e := by
      simp only [ticket,ite_eq_right he,Nat.cast_add,Nat.cast_one]
      linarith only [(le_div_iff₀ he').mp hf]
    have hb := hi.2
    unfold anchor goalWt at hdiv
    unfold goalBase at hb
    have hu : (e:ℝ) * ticket p ε D e m ≤ x + 1280/1000*(ε*D) - 190/1000 * (ε*D) * e := by
      unfold x
      linarith only [hdiv,hb,mul_le_mul_of_nonneg_right hbig he'.le]
    have hv : (ticket p ε D e m : ℝ) ≤
        1.09*(ε*D) - (weight (wt p) (tailPart m) - D - x) := by
      have hw := h.exactWeight
      rw [weight_pow,wt_split] at hw
      apply le_of_mul_le_mul_left _ he'
      unfold x
      linarith only [hdiv,hw,mul_le_mul_of_nonneg_right hbig he'.le,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) (m (1,0))) he'.le]
    rw [codes]
    refine mem_sigma.mpr ⟨mem_insert_of_mem (mem_Icc.mpr ⟨he2, Nat.le_floor
      ((le_div_iff₀ (by positivity)).mpr ?_)⟩), ?_⟩
    · change _ ≤ x + 1280/1000*(ε*D)
      linarith only [hu, mul_nonneg he'.le (Nat.cast_nonneg (α:=ℝ) (ticket p ε D e m))]
    · rw [ite_eq_right he]
      refine mem_Ioc.mpr ⟨hk, Nat.le_floor ?_⟩
      apply le_min _ (hv.trans (le_max_left ..))
      rw [le_div_iff₀ he', mul_comm]
      exact hu.trans (le_max_left ..)

lemma tail_inside (hp : 0 < p) (hb : L ≤ s*(D:ℝ)) {m : Exps s}
    (hm : weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he : weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0, 0)) (m (1, 0)), reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart, hi']
  · rename_i hi
    suffices ((tailPart m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((tailPart m) i : ℝ) * energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb))

/-! ### Lower bound on available inputs -/

public lemma inputs_clipped (p s D : ℕ) [NeZero s] (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ m ∈ U, Input p D L m) ∧
      (∑ x ∈ grid p s D L, max ((D:ℝ) - weight (wt p) x) 0) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d, Finsupp.weight_apply, Finsupp.sum, wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q : (_ : Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x, i⟩, hxi, rfl⟩ := mem_image.mp hm
    obtain ⟨hx, hi⟩ := mem_sigma.mp hxi
    have hi' : i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk, extendTerm, map_add, Finsupp.weight_single]
      rw [← hd]
      simp only [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one]
      exact_mod_cast (show d x + i + (D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1, heq, (decode q' hq').1]
      · rw [← (decode q hq).2, heq, (decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma, Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd]
    apply max_le _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add]
    exact_mod_cast le_tsub_add

public theorem violations (hp : 0 < p) (hb : L ≤ s*(D:ℝ)) (hbig : 100000 ≤ ε * D) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e m, Bad p ε D L e m ↔ (e, m) ∈ B) ∧
      (B.card:ℝ) ≤ ∑ x ∈ grid p s D L, cost (cap p s D (ε*D)) (ε*D) (weight (xWt p) x - D/2) (weight (wt p) x - D) := by
  let S := {q : ℕ × Exps s | Bad p ε D L q.1 q.2}
  let pool := (grid p s D L).sigma fun x => codes (ε*D) (weight (xWt p) x - D/2) (weight (wt p) x - D)
  let enc (q : ℕ × Exps s) : (_ : Exps s) × ((_ : ℕ) × ℕ) :=
    ⟨tailPart q.2, q.1, ticket p ε D q.1 q.2⟩
  have henc : Set.MapsTo enc S pool := by
    rintro ⟨e, m⟩ (h : Bad p ε D L e m)
    exact mem_sigma.mpr ⟨tail_inside hp hb h.energy_le, ticket_mem hbig h⟩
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
  apply le_trans _ (le_max_right ..)
  exact single_le_sum (f:=fun y => ⌊(weight (xWt p) y - D/2 + 1280/1000*(ε*D)) / (190/1000 * (ε*D))⌋₊)
    (fun _ _ => Nat.zero_le _) (mem_filter.mp hx).1

end OAI.NumberTheory.ABC.Count.Joint
