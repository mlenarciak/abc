module

/- Adapted from Encoding.lean in OpenAI/math, revision 0a7d702, Apache-2.0. -/
public import QuadReserve
import all OAI.NumberTheory.ABC.Count.Encoding
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

variable [NeZero s] {L : ℝ}

public structure Axis (p D : ℕ) (E θ L : ℝ) (x : Exps s) : Prop where
  degree : weight (wt p) x = D
  cutoff : weight (energy' p θ) x ≤ L
  left_base : D/18-E ≤ (x (0,0):ℝ)
  right_base : D/18-E ≤ (x (1,0):ℝ)
  left : D/2-E ≤ weight (xWt p) x
  right : weight (xWt p) x ≤ D/2+E

private lemma extend_energy' (_hθ : 0 ≤ θ) (x : Exps s) (i j : ℕ) :
    weight (energy' p θ) (extendTerm x i j) = weight (energy' p θ) x := by
  simp [extendTerm,Finsupp.weight_single,energy'_zero]

private lemma no_base' {x : Exps s} (hx : x ∈ grid' p s D θ L) (i : Fin 2) :
    x (i, 0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i, 0)

private lemma recover' {x : Exps s} (hx : x ∈ grid' p s D θ L) (i j : ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0, 0) = i := by
  constructor
  · ext ⟨a, b⟩
    by_cases hb : b = 0
    · subst b; simp [tailPart,no_base' hx]
    simp [tailPart,extendTerm,hb]
  · simp [extendTerm,no_base' hx]

public lemma inputs' (hp : 0 < p) (h : Params s p D k R E m t α θ) (L : ℝ) :
    ∃ U : Finset (Exps s),
      (∀ x ∈ U, Axis p D E θ L x) ∧
      (∑ x ∈ grid' p s D θ L, credit p D E R θ x) ≤ U.card := by
  let d (x : Exps s) := weight (fun i : Slot s => p^i.2.val) x
  let a (x : Exps s) := weight (fun i : Slot s => if i.1 = 0 then p^i.2.val else 0) x
  have hd (x) : (d x : ℝ) = weight (wt p) x := by
    simp [d,Finsupp.weight_apply,Finsupp.sum,wt]
  have ha (x) : (a x : ℝ) = weight (xWt p) x := by
    simp [a,Finsupp.weight_apply,Finsupp.sum,xWt,wt,apply_ite Nat.cast]
  have had (x) : a x ≤ d x := by
    simp only [a,d,Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by split <;> simp)
  let start (x : Exps s) := D/2 - a x
  let num (x : Exps s) := if 9*a x ≤ 4*D ∧ 9*(d x-a x) ≤ 4*D then ⌊E⌋₊+1 else 0
  let pool := (grid' p s D θ L).sigma fun x => range (num x)
  let mk (q : (_ : Exps s) × ℕ) :=
    extendTerm q.1 (start q.1 + q.2) (D - d q.1 - (start q.1 + q.2))
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨y,i⟩,hyi,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hi⟩ := mem_sigma.mp hyi
    have hi' : i < num y := mem_range.mp hi
    have hb : 9*a y ≤ 4*D ∧ 9*(d y-a y) ≤ 4*D := by
      by_contra hn
      simp [num,hn] at hi'
    simp only [num,ite_eq_left hb] at hi'
    have hEi : (i:ℝ) ≤ E :=
      le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi')) (Nat.floor_le h.Epos.le)
    have h₀ : 18*i ≤ D := by
      exact_mod_cast (show 18*(i:ℝ) ≤ D by linarith only [hEi,h.ratio,h.Epos])
    have ha₀ := had y
    have he : a y + (start y + i) = D/2+i := by unfold start; have := had y; omega
    have hh : D ≤ 2*(a y+(start y+i))+1 := by omega
    have hh' : 2*(a y+(start y+i)) ≤ D + 2*i := by omega
    have hw : weight (xWt p) (mk ⟨y,i⟩) = ((a y + (start y + i):ℕ):ℝ) := by
      simp only [mk,extendTerm,map_add,Finsupp.weight_single]
      rw [← ha]
      simp [xWt,wt]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · simp only [mk,extendTerm,map_add,Finsupp.weight_single]
      rw [← hd]
      simp only [wt,Fin.val_zero,pow_zero,nsmul_eq_mul,mul_one]
      exact_mod_cast (show d y + (start y+i) + (D-d y-(start y+i)) = D by omega)
    · dsimp only [mk]
      rw [extend_energy' (by linarith only [h.hθ])]
      exact (mem_filter.mp hy).2

    · have h₁ : (D:ℝ) ≤ 18*↑(start y + i:ℕ)+18 := by
        exact_mod_cast (show D ≤ 18*(start y+i)+18 by omega)
      simp [mk,extendTerm,no_base' hy] at h₁ ⊢
      linarith only [h₁,h.hE]
    · have h₁ : (D:ℝ) ≤ 18*↑(D-d y-(start y+i):ℕ)+18*(i:ℝ) := by
        exact_mod_cast (show D ≤ 18*(D-d y-(start y+i))+18*i by omega)
      simp [mk,extendTerm,no_base' hy]
      linarith only [h₁,hEi]
    · rw [hw]
      have h₁ : (D:ℝ) ≤ 2*((a y + (start y + i):ℕ):ℝ)+1 := by exact_mod_cast hh
      linarith only [h₁,h.hE]
    · rw [hw]
      have h₁ : 2*((a y + (start y + i):ℕ):ℝ) ≤ D + 2*(i:ℝ) := by exact_mod_cast hh'
      linarith only [h₁,hEi]
  · have decode (q) (hq : q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0, 0) = start q.1 + q.2 :=
      recover' (mem_sigma.mp hq).1 _ _
    have hinj : Set.InjOn mk pool := by
      intro q hq q' hq' heq
      have h₁ : q.1=q'.1 := by rw [← (decode q hq).1, heq, (decode q' hq').1]
      have h₂ : start q.1 + q.2 = start q'.1 + q'.2 := by
        rw [← (decode q hq).2, heq, (decode q' hq').2]
      rw [h₁] at h₂
      exact Sigma.ext h₁ (heq_of_eq (Nat.add_left_cancel h₂))
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma,Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_

    rw [card_range]
    dsimp only [num]
    split
    · exact (credit_le x h.Epos.le).trans (by simpa using (Nat.lt_floor_add_one E).le)
    · rename_i hn
      rw [Nat.cast_zero]
      by_cases h₀ : 9*a x ≤ 4*D
      · have h₁ : 4*(D:ℝ) ≤ 9*↑(d x-a x:ℕ) := by exact_mod_cast (show 4*D ≤ 9*(d x-a x) by omega)
        rw [Nat.cast_sub (had x),hd,ha,← weight_sub] at h₁
        have hw : (wt p - xWt p : Slot s → ℝ) = side p 1 := by
          ext ⟨i,j⟩
          fin_cases i <;> simp [side,xWt]
        rw [hw] at h₁
        exact credit_nonpos hp h 1 h₁
      · have h₁ : 4*(D:ℝ) ≤ 9*(a x:ℝ) := by exact_mod_cast (show 4*D ≤ 9*a x by omega)
        rw [ha] at h₁
        exact credit_nonpos hp h 0 h₁

end ABCHeight.Quad
