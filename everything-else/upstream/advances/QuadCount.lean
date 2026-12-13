module

/- Adapted from the finite linear system in OpenAI/math, revision
   0a7d702, Apache-2.0. Balance imposed on both input coordinates
   removes all but one first-power list. -/
public import QuadCodes
public import QuadLine
public import OAI.NumberTheory.ABC.Count.Main
public import OAI.NumberTheory.ABC.Rational.Directions
import all OAI.NumberTheory.ABC.Count.Encoding
import all OAI.NumberTheory.ABC.Count.Recipe
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

open MvPolynomial

variable {u L : ℝ} [NeZero s]

set_option maxHeartbeats 450000 in
private lemma pack (hp : 0 < p) (h : Params s p D k R (u*D) m t α θ) :
    ∃ (L : ℝ) (U : Finset (Exps s)) (B : Fin 3 → Finset (ℕ × Exps s)),
      (∑ i, (B i).card) < U.card ∧
      (∀ a ∈ U, Axis p D (u*D) θ L a) ∧
      (∀ i e a, Bad i p D u t α θ L e a ↔ (e,a) ∈ B i) := by
  obtain ⟨L,hb,hg⟩ := reserve hp h
  obtain ⟨U,hU,huc⟩ := inputs' hp h L
  choose B hB hbc using violations h hb
  refine ⟨L,U,B,?_,hU,hB⟩
  have hh := sum_le_sum (s:=univ) (fun i _ => hbc i)
  rw [← Nat.cast_lt (α:=ℝ),Nat.cast_sum]
  refine (hh.trans_lt ?_).trans_le huc
  unfold net at hg
  rw [sum_sub_distrib] at hg
  have h₀ : (∑ n ∈ range (depth s),
      ∑ x ∈ postGrid p s D θ (L - strongShift D (u*D) n), strongFee n*weight (xWt p) x/2) =
      outlay p s D θ L (strongShift D (u*D)) strongFee (fun x => weight (xWt p) x) / 2 := by
    simp only [outlay,div_eq_mul_inv,sum_mul]
  have h₁ : (∑ n ∈ range (depth s),
      ∑ _x ∈ postGrid p s D θ (L - weakShift D α t θ n), weakFee D t n) =
      outlay p s D θ L (weakShift D α t θ) (weakFee D t) (fun _ => 1) := by
    simp only [outlay,mul_one]
  rw [Fin.sum_univ_three]
  simp only [sum_range_succ',shift,fee,row_zero,row_succ,show (0:Fin 3)≠2 by decide,
    show (1:Fin 3)≠2 by decide,ite_false,ite_true,sub_zero,sum_const_zero,add_zero,h₀,h₁]
  change _ + _ + (outlay p s D θ L (weakShift D α t θ) (weakFee D t) (fun _ => 1)+_) < _
  linarith only [hg]

variable [Fact p.Prime] {K : Type} [Field K]
  {f : WP (Fin 2) s K}

omit [NeZero s] in
/-- All placements of the weak member of a rational triple are compatible. -/
public lemma compatible (i : Fin 3) :
    Compatible (p:=p) (s:=s) (K:=K) (fun j => Rational.fromDir (Equiv.swap i 2 j)) := by
  fin_cases i
  · refine ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], ?_⟩
    simp [show Equiv.swap (0:Fin 3) 2 1 = 1 by decide,Rational.fromDir,Matrix.one_fin_two]
  · refine ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], ?_⟩
    simp [show Equiv.swap (1:Fin 3) 2 0 = 0 by decide,Rational.fromDir,Matrix.one_fin_two]
  · refine ⟨1,1,?_⟩
    simp [Rational.fromDir]

omit [NeZero s] in
private lemma low_row (C' : Matrix (Fin 2) (Fin 2) (W p s K)) (a : Fin 2) (ha : C' a 1 = 0)
    (hf : Low (fun i : Slot s => if i.1 = a then wt p i else 0) E f) :
    Low (xWt p) E (pull C' f) := by
  apply hf.waeval
  intro i j
  by_cases hi : i=a
  · subst i
    have hh : WLow (xWt p) 1 ((C'.map (W.map C)).mulVec wx a) := by
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply,Matrix.map_apply,ha,
        map_zero,zero_mul,add_zero,← zero_add (1:ℝ)]
      exact WLow.map_C.mul fun j => by
        rw [slot_wx]
        exact Low.X (by simp [xWt,wt])
    simpa [wt] using hh j
  · simp only [ite_eq_right hi]
    exact Low.any (fun i => by unfold xWt wt; split <;> positivity)

private lemma axis_first (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K))
    (h₀ : c 0 0 1 = 0) (h₁ : c 1 1 1 = 0)
    (hf : ∀ a ∈ f.support, Axis p D (u*D) θ L a)
    (i : Fin 3) (hi : i ≠ 2) : Low (xWt p) ((1/2-u)*D) (pull (c i) f) := by
  have hx : i=0 ∨ i=1 := by omega
  rcases hx with rfl|rfl
  · refine low_row _ 0 h₀ ?_
    intro a ha
    change _ ≤ weight (xWt p) a
    linarith only [(hf a ha).left]
  · refine low_row _ 1 h₁ ?_
    have hw : (fun i : Slot s => if i.1 = 1 then wt p i else 0) = wt p - xWt p := by
      ext ⟨i,j⟩
      fin_cases i <;> simp [xWt]
    intro a ha
    rw [hw,weight_sub,(hf a ha).degree]
    linarith only [(hf a ha).right]

private lemma low_base (C' : Matrix (Fin 2) (Fin 2) (W p s K)) (a : Fin 2) (ha : C' a 1 = 0)
    (hf : ∀ b ∈ f.support, E ≤ (b (a,0):ℝ)) :
    Low xBase E (pull C' f) := by
  have hh : Low (Pi.single (a,(0:Fin s)) (1:ℝ)) E f := by
    intro b hb
    rw [Finsupp.weight_single_index,nsmul_eq_mul,mul_one]
    exact hf b hb
  apply hh.waeval
  have hx : ∀ i : Slot s, 0 ≤ xBase i := by
    intro i
    unfold xBase
    split <;> norm_num
  intro i j
  by_cases hw : (i,j)=(a,(0:Fin s))
  · have hi := Prod.mk.inj hw
    rw [hi.1,hi.2,Pi.single_eq_same]
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.map_apply,Matrix.map_apply,ha,
      map_zero,zero_mul,add_zero,← W.base_apply,map_mul,base_wx]
    exact Low.mul_left (Low.X (by simp [xBase])) hx
  · rw [Pi.single_eq_of_ne hw]
    exact Low.any hx

private lemma axis_base (c : Fin 3 → Matrix (Fin 2) (Fin 2) (W p s K))
    (h₀ : c 0 0 1 = 0) (h₁ : c 1 1 1 = 0)
    (hf : ∀ a ∈ f.support, Axis p D (u*D) θ L a)
    (i : Fin 3) (hi : i ≠ 2) : Low xBase (D/18-u*D) (pull (c i) f) := by
  have hx : i=0 ∨ i=1 := by omega
  rcases hx with rfl|rfl
  · exact low_base _ 0 h₀ (fun a ha => (hf a ha).left_base)
  · exact low_base _ 1 h₁ (fun a ha => (hf a ha).right_base)

variable [CharP K p]

private lemma meets (h : Params s p D k R (u*D) m t α θ)
    (hd : Homog (wt p) D f) (henergy : Deg (energy' p θ) L f)
    (i : Fin 3) (hax : i≠2 → Low (xWt p) ((1/2-u)*D) f)
    (hbase : i≠2 → Low xBase (D/18-u*D) f)
    (hkill : ∀ e a, Bad i p D u t α θ L e a → (powX p e f).coeff a = 0) :
    Start p u t α D i f := by
  have hx : Low (xWt p) (first i u α D) f := by
    by_cases hi : i=2
    · subst i
      intro a ha
      apply le_of_not_gt
      intro hh
      refine (mem_support_iff.mp ha) ?_
      rw [← powX_one (p:=p) f]
      refine hkill 1 a ⟨Nat.zero_lt_one,?_,?_,?_⟩
      · exact homog_pow hd 1 a (by simpa using ha)
      · simpa only [Nat.sub_self,shift,sub_zero,grade,ite_true] using henergy a ha
      · simpa [first] using hh
    · simpa only [first,ite_eq_right hi] using hax hi
  refine ⟨hx,fun e he a ha => ?_⟩
  change base i u t D e ≤ weight xBase a
  rw [xBase_eq]
  by_cases he' : e=1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    unfold base
    split
    · push_cast; simp; linarith only [Nat.cast_nonneg (α:=ℝ) D]
    · push_cast
      linarith only [h.Epos,(Nat.cast_nonneg D : (0:ℝ) ≤ D)]
  · apply le_of_not_gt
    intro hh
    refine (mem_support_iff.mp ha) (hkill e a ⟨he,homog_pow hd e a ha,?_,by
      rw [ite_eq_right he']; exact ⟨low_pow hx e a ha,hh⟩⟩)
    obtain ⟨n,rfl⟩ : ∃ n,e=n+2 := ⟨e-2,by omega⟩
    rw [show n+2-1=n+1 by omega,grade,ite_eq_right (Nat.succ_ne_zero n)]
    by_cases hi : i=2
    · subst i
      have ht := violation_shift (by linarith only [h.hθ] : 0 ≤ θ) h.hθ'.le (by omega) henergy hx ha hh.le
        (Low.any (fun i => by unfold xBase; split <;> norm_num))
      linarith only [ht,shift_bound D n u t α θ]
    · have ht := violation_shift (by linarith only [h.hθ] : 0 ≤ θ) h.hθ'.le (by omega)
        henergy hx ha hh.le (hbase hi)
      linarith only [ht,strong_bound h hi n]

/-- Distinct input and output energies give a logarithmically enhanced weak order. -/
public theorem count_input : CountInput := by
  intro p s T k _ _ K _ _ u t α D hD hu hM hk₁ hk₂ ha ht hT hkp c hc
  let d := T*p^(s-1)
  have hDd : D = (d:ℝ) := by simp [d,hD]
  rw [hDd]
  have hd : s^3 * p^(s-1) ≤ d := Nat.mul_le_mul_right _ hT
  have hp := (Fact.out (p:=p.Prime)).pos
  obtain ⟨R,h⟩ := params hkp hM hk₁ hk₂ ha ht hd
  rw [← hu] at h
  obtain ⟨L,U,B,hcard,hU,hB⟩ := pack hp h
  obtain ⟨A,A',hA,h₀,h₁⟩ := hc
  have htotal : Fintype.card ((i : Fin 3) × B i) < U.card := by
    simpa only [Fintype.card_sigma,Fintype.card_coe] using hcard
  let ℓ : ((i : Fin 3) × B i) → WP (Fin 2) s K →ₗ[K] K := fun ⟨i,q⟩ =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (A*c i)).toLinearMap
  obtain ⟨f,hf,hsupp,hkill⟩ := solve htotal ℓ
  have hg : Homog (wt p) d f := fun a ha => (hU a (hsupp ha)).degree
  refine ⟨pull A f,?_,homog_pull _ hg,fun i => ?_⟩
  · intro hn
    have ht := congrArg (pull A') hn
    rw [pull_pull,hA,pull_one,map_zero] at ht
    exact hf ht
  · rw [pull_pull]
    apply meets (L:=L) h (homog_pull _ hg) (pull_energy h.hθ'.le _ (fun a ha => (hU a (hsupp ha)).cutoff))
    · exact axis_first (fun j => A*c j) h₀ h₁ (fun a ha => hU a (hsupp ha)) i
    · exact axis_base (fun j => A*c j) h₀ h₁ (fun a ha => hU a (hsupp ha)) i
    · exact fun e a hbad => hkill ⟨i,⟨(e,a),(hB i e a).mp hbad⟩⟩

#print axioms count_input
end ABCHeight.Quad
