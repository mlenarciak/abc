module

/- Adapted from Encoding.lean in OpenAI/math, revision 0a7d702, Apache-2.0.
   A separate cutoff is now charged for each power. -/
public import QuadInput
public import QuadLine
import all QuadInput
import all OAI.NumberTheory.ABC.Count.Encoding
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

variable {u L : ℝ} {i : Fin 3}

@[expose] public section

def shift (i : Fin 3) (D : ℕ) (E α t θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if i=2 then weakShift D α t θ n else strongShift D E n

def fee (i : Fin 3) (p D : ℕ) (α t : ℝ) : ℕ → Exps s → ℝ
  | 0,x => if i=2 then put α D (weight (xWt p) x) else 0
  | n+1,x => if i=2 then weakFee D t n else strongFee n * weight (xWt p) x/2

structure Bad [NeZero s] (i : Fin 3) (p D : ℕ) (u t α θ L : ℝ) (e : ℕ) (a : Exps s) : Prop where
  pos : 0 < e
  exactWeight : weight (powWt p e) a = e * (D:ℝ)
  energy_le : weight (grade p θ (e-1)) a ≤ L - shift i D (u*D) α t θ (e-1)
  issue : if e = 1 then i=2 ∧ weight (xWt p) a < α*D
    else e*first i u α D ≤ weight (xWt p) a ∧ (a (0,0):ℝ) < base i u t D e

end

public lemma shift_bound (D n : ℕ) (u t α θ : ℝ) :
    shift 2 D (u*D) α t θ (n+1) =
      θ * (((n+2:ℕ):ℝ)-2) * first 2 u α D - θ * base 2 u t D (n+2) := by
  simp only [first,base,shift,weakShift,ite_true]
  push_cast
  ring

public lemma strong_bound (h : Params s p D k R (u*D) m t α θ)
    (hi : i ≠ 2) (n : ℕ) :

    shift i D (u*D) α t θ (n+1) ≤
      θ * ((((n+2:ℕ):ℝ)-2)*first i u α D - base i u t D (n+2) + 2*(D/18-u*D)) := by
  simp only [first,base,shift,strongShift,ite_eq_right hi]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h.theta (Nat.cast_nonneg D),
    mul_le_mul_of_nonneg_right h.theta (mul_nonneg (Nat.cast_nonneg n) h.Epos.le),
    mul_le_mul_of_nonneg_right h.theta h.Epos.le,
    mul_nonneg (Nat.cast_nonneg n) h.Epos.le,h.Epos,(Nat.cast_nonneg D : (0:ℝ) ≤ D)]

private lemma shift_lower (h : Params s p D k R E m t α θ) (i : Fin 3) (n : ℕ)
    (hn : n ≠ 1) : n*E/2 ≤ shift i D E α t θ n := by
  cases n with
  | zero => simp [shift]
  | succ n =>
    rw [shift,Nat.cast_succ]
    split
    · cases n with
      | zero => omega
      | succ n =>
        rw [Nat.cast_succ]
        linarith only [shift_tail h n,h.ratio,
          mul_le_mul_of_nonneg_left h.ratio (Nat.cast_nonneg n),h.Epos,
          mul_nonneg (Nat.cast_nonneg n) h.Epos.le]
    · unfold strongShift
      exact le_add_of_nonneg_left (by positivity)

private lemma shift_floor (h : Params s p D k R E m t α θ) (i : Fin 3) (n : ℕ) :
    -(D:ℝ) ≤ shift i D E α t θ n := by
  by_cases hn : n=1
  · subst n
    rw [shift]
    split
    · simp only [weakShift,Nat.cast_zero,zero_mul,zero_div,zero_sub,sub_zero,mul_neg]
      have ht := mul_le_of_le_one_left (mul_nonneg h.tpos.le (Nat.cast_nonneg D)) h.hθ'.le
      linarith only [ht,mul_le_mul_of_nonneg_right h.hstrike (Nat.cast_nonneg D),
        Nat.cast_nonneg (α:=ℝ) D]
    · have he := h.Epos
      exact le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (by unfold strongShift; positivity)
  have he := h.Epos
  exact le_trans (le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
    (shift_lower h i n hn)

variable [NeZero s] {a a' : Exps s} {e : ℕ}

private lemma tail_grid (h : Params s p D k R E m t α θ) {n : ℕ}
    (hL : L ≤ s*(D:ℝ)+D) (ha : weight (grade p θ n) a ≤ L) :
    tailPart a ∈ rowGrid p s D θ L n := by
  have hn (i : Slot s) : 0 ≤ grade p θ n i :=
    le_trans (energy'_nonneg h.hθ'.le ..) (grade_ge (by linarith only [h.hθ]) ..)
  have he : weight (grade p θ n) (tailPart a) ≤ L := by
    refine le_trans ?_ ha
    rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum_fintype,Finsupp.sum_fintype]
      <;> try simp only [nsmul_eq_mul,Nat.cast_zero,zero_mul,implies_true]

    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hn i)
    simp [tailPart, Finsupp.filter_apply]
    split <;> simp
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_),he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [tailPart,hi']
  · rename_i hi
    suffices ((tailPart a) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 3 ≤ grade p θ n i :=
      (h.hlo i (Nat.pos_of_ne_zero hi)).trans (grade_ge (by linarith only [h.hθ]) ..)
    have hcoord : ((tailPart a) i : ℝ) * grade p θ n i ≤ weight (grade p θ n) (tailPart a) := by
      rw [Finsupp.weight_apply,Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        exact mul_nonneg (Nat.cast_nonneg _) (hn j)
      · simp
    have hs : (2:ℝ) ≤ s := by exact_mod_cast h.hs
    linarith only [hcoord,he,hL,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg ((tailPart a) i)),Nat.cast_nonneg (α:=ℝ) D]

private lemma depth_bound (h : Params s p D k R (u*D) m t α θ)
    (hL : L ≤ s*(D:ℝ)) (ha : Bad i p D u t α θ L e a) : e-1 ≤ depth s := by
  by_cases hw : e-1=1
  · rw [hw,depth]
    have := h.hs
    have hh := Nat.mul_self_le_mul_self this
    rw [sq]
    omega
  have he : 0 ≤ weight (grade p θ (e-1)) a := by
    simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (le_trans (energy'_nonneg h.hθ'.le ..) (grade_ge (by linarith only [h.hθ]) ..))
  have hc : ((e-1:ℕ):ℝ)*(u*D)/2 ≤ s*D := by
    linarith only [shift_lower h i (e-1) hw,ha.energy_le,he,hL]
  have hD : u*D*(s:ℝ)=D := by rw [h.heq,h.hEm]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [depth,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  apply le_of_mul_le_mul_right _ h.Epos
  linarith only [hc,congrArg (fun x : ℝ => s*x) hD]

omit [NeZero s] in
private lemma fee_nonneg (h : Params s p D k R E m t α θ) (i : Fin 3) (n : ℕ) (x : Exps s) :
    0 ≤ fee i p D α t n x := by
  cases n with
  | zero => rw [fee]; split; exact le_max_right ..; exact le_rfl
  | succ n =>
    rw [fee]
    split
    · unfold weakFee
      have := h.tpos
      split <;> positivity
    · have := x_nonneg p x
      unfold strongFee
      positivity

private def ticket (i : Fin 3) (u t : ℝ) (D e : ℕ) (a : Exps s) : ℕ :=
  (if e=1 then a (0,0) else (⌊base i u t D e⌋₊ - a (0,0))/e)+1

private lemma floor_ge (h : Bad i p D u t α θ L e a) (he : e≠1) :
    a (0,0) ≤ ⌊base i u t D e⌋₊ :=
  Nat.le_floor ((ite_eq_right he ▸ h.issue).2.le)

-- Integer stride argument from ShiftCodes.
private lemma stride {i j i' j' b : ℕ} (he : 0 < e) (hi : i ≤ b) (hi' : i' ≤ b)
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

private lemma ticket_inj (h : Bad i p D u t α θ L e a) (h' : Bad i p D u t α θ L e a')
    (ht : tailPart a = tailPart a') (heq : ticket i u t D e a = ticket i u t D e a') :
    a = a' := by
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow a,weight_pow a',ht,add_assoc,add_assoc] at hw
  have hh : a (0,0)+a (1,0)*e = a' (0,0)+a' (1,0)*e := by exact_mod_cast add_left_cancel hw
  have h0 : a (0,0) = a' (0,0) := by
    by_cases he : e = 1
    · simpa [ticket,he] using heq
    · exact stride h.pos (floor_ge h he) (floor_ge h' he) hh (by simpa [ticket,he] using heq)
  rw [h0] at hh
  have h1 := Nat.eq_of_mul_eq_mul_right h.pos (Nat.add_left_cancel hh)
  nth_rw 1 [← reconstruct a,← reconstruct a']
  rw [ht,h0,h1]

private lemma ticket_bound (h : Params s p D k R (u*D) m t α θ)
    (ha : Bad i p D u t α θ L e a) :
    (ticket i u t D e a : ℝ) ≤ fee i p D α t (e-1) (tailPart a) := by
  have hi := ha.issue
  split at hi
  · rename_i he
    subst e
    obtain ⟨rfl,hh⟩ := hi
    rw [weight_x] at hh
    simp only [Nat.sub_self,fee,ite_true,ticket,Nat.cast_add,Nat.cast_one]
    exact le_trans (by linarith only [hh]) (le_max_left ..)
  · rename_i he
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hdiv : (e:ℝ)*ticket i u t D e a ≤ ⌊base i u t D e⌋₊ - (a (0,0):ℝ) + e := by
      rw [← Nat.cast_sub (floor_ge ha he)]
      simp only [ticket,ite_eq_right he,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
      exact add_le_add (by exact_mod_cast Nat.mul_div_le (⌊base i u t D e⌋₊ - a (0,0)) e)
        le_rfl
    have hdiv := hdiv.trans (add_le_add (sub_le_sub hf le_rfl) le_rfl)
    have hx := hi.1
    have ht : 0 ≤ (ticket i u t D e a:ℝ) := by positivity
    rw [weight_x] at hx
    obtain ⟨n,rfl⟩ : ∃ n, e=n+2 := ⟨e-2,by have := ha.pos;omega⟩
    rw [show n+2-1=n+1 by omega,fee]
    split
    · rename_i hw
      rw [base,ite_eq_left hw] at hdiv
      push_cast at hf hdiv

      cases n with
      | zero =>
        rw [weakFee,ite_eq_left rfl]
        rw [Nat.cast_zero] at hdiv
        linarith only [hdiv,h.hweight,h.hE,(Nat.cast_nonneg (a (0,0)) : (0:ℝ) ≤ a (0,0))]
      | succ n =>
        rw [weakFee,ite_eq_right (Nat.succ_ne_zero n)]
        rw [Nat.cast_succ] at hdiv
        have hh : 0 < (n:ℝ)+1+2 := by positivity
        apply le_of_mul_le_mul_left _ hh
        have hs := mul_le_mul_of_nonneg_right h.hstrike (Nat.cast_nonneg D)
        have hD : 1000 ≤ (D:ℝ) := by linarith only [h.hE,h.ratio]
        linarith only [hdiv,hs,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
          hD,mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg n),
          (Nat.cast_nonneg (a (0,0)) : (0:ℝ) ≤ a (0,0))]
    · rename_i hw
      rw [base,ite_eq_right hw] at hdiv
      rw [first,ite_eq_right hw] at hx
      push_cast at hf hx hdiv
      have hh : 0 < (n:ℝ)+2 := by positivity
      rw [strongFee]
      field_simp
      linarith only [hf,hx,hdiv,h.hE,
        mul_le_mul_of_nonneg_left h.hE (Nat.cast_nonneg n),
        (Nat.cast_nonneg D : (0:ℝ) ≤ D)]

public theorem violations (h : Params s p D k R (u*D) m t α θ)
    (hL : L ≤ s*(D:ℝ)) (i : Fin 3) :
    ∃ B : Finset (ℕ × Exps s),
      (∀ e a, Bad i p D u t α θ L e a ↔ (e,a) ∈ B) ∧
      (B.card:ℝ) ≤ ∑ n ∈ range (depth s + 1),
        ∑ x ∈ rowGrid p s D θ (L - shift i D (u*D) α t θ n) n, fee i p D α t n x := by
  let S := {q : ℕ × Exps s | Bad i p D u t α θ L q.1 q.2}
  let pool := (range (depth s + 1)).sigma fun n =>
    (rowGrid p s D θ (L - shift i D (u*D) α t θ n) n).sigma fun x => Ioc 0 ⌊fee i p D α t n x⌋₊
  let enc (q : ℕ × Exps s) : (_ : ℕ) × ((_ : Exps s) × ℕ) :=
    ⟨q.1-1,tailPart q.2,ticket i u t D q.1 q.2⟩
  have henc : Set.MapsTo enc S pool := by
    rintro ⟨e,a⟩ (ha : Bad i p D u t α θ L e a)
    have hh := shift_floor h i (e-1)
    have hn := mul_nonneg (Nat.cast_nonneg (e-1) : (0:ℝ) ≤ ↑(e-1:ℕ)) h.Epos.le
    have ht := tail_grid h (by linarith only [hh,hL,hn]) ha.energy_le
    exact mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (depth_bound h hL ha)),
      mem_sigma.mpr ⟨ht,mem_Ioc.mpr ⟨Nat.succ_pos _,Nat.le_floor
        (by simpa only [enc,Nat.cast_add,Nat.cast_one] using ticket_bound h ha)⟩⟩⟩
  have hinj : Set.InjOn enc S := by
    rintro ⟨e,a⟩ (ha : Bad i p D u t α θ L e a) ⟨e',a'⟩ (ha' : Bad i p D u t α θ L e' a') heq
    simp only [enc,Sigma.mk.injEq,heq_eq_eq] at heq
    obtain ⟨he,ht,hmark⟩ := heq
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
  simp only [card_sigma,Nat.cast_sum,Nat.card_Ioc,Nat.sub_zero]
  exact sum_le_sum fun n _ => sum_le_sum fun x _ => Nat.floor_le (fee_nonneg h i n x)

end ABCHeight.Quad
