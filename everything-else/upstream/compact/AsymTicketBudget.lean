module

/- Adapted from OpenAI's openai/math, revision 0a7d702, Apache-2.0.
   The asymmetric choice of three systems and exact symmetry cancellation
   replace the original three-fold moment criterion. -/
public import AsymRates
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Asym

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R E m : ℝ}

private def swap (x : Exps s) : Exps s :=
  Finsupp.mapDomain (Equiv.prodCongr (Equiv.swap (0:Fin 2) 1) (Equiv.refl (Fin s))) x

private lemma swap_swap (x : Exps s) : swap (swap x) = x := by
  ext ⟨i,j⟩
  unfold swap
  rw [Finsupp.mapDomain_equiv_apply,Finsupp.mapDomain_equiv_apply]
  simp

private lemma swap_mem {x : Exps s} (hx : x ∈ Iic (box s D)) :
    swap x ∈ Iic (box s D) := by
  refine mem_Iic.mpr ?_
  rintro ⟨i,j⟩
  rw [swap,Finsupp.mapDomain_equiv_apply]
  exact mem_Iic.mp hx (Equiv.swap (0:Fin 2) 1 i,j)

private lemma swap_weight (x : Exps s) (w : Slot s → ℝ) :
    weight w (swap x) = x.sum fun i c =>
      c • w (Equiv.prodCongr (Equiv.swap (0:Fin 2) 1) (Equiv.refl (Fin s)) i) := by
  rw [swap,Finsupp.weight_apply,Finsupp.sum_mapDomain_index]
  · simp
  · simp [add_smul]

private lemma swap_x (x : Exps s) :
    weight (xWt p) (swap x) = weight (wt p) x - weight (xWt p) x := by
  rw [swap_weight,Finsupp.weight_apply,Finsupp.weight_apply]
  simp only [Finsupp.sum,← sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [xWt,wt]

private lemma swap_balance (p s D : ℕ) (R : ℝ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (2*weight (xWt p) x-weight (wt p) x) = 0 := by
  have hh : ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (weight (wt p) x-weight (xWt p) x) =
      ∑ x ∈ Iic (box s D), mass (energy p) R x * weight (xWt p) x := by
    refine sum_bij' (fun x _ => swap x) (fun x _ => swap x)
      (fun x hx => swap_mem hx) (fun x hx => swap_mem hx)
      (fun x _ => swap_swap x) (fun x _ => swap_swap x) ?_
    intro x _
    rw [swap_x]
    have he : weight (energy p) (swap x) = weight (energy p) x := by
      rw [swap_weight,Finsupp.weight_apply]
      rfl
    simp [mass,he]
  have h := sub_eq_zero.mpr hh.symm
  rw [← sum_sub_distrib] at h
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h
  ring

@[expose] public def cost (i : Fin 3) (J : ℕ) (D E x : ℝ) :=
  (if i=2 then put D x else D/2-E/2-x) + series J D E x

public lemma cost_nonneg (h : Params s p D R E m) (i : Fin 3) (J : ℕ) (x : ℝ) :
    0 ≤ cost i J D E x := by
  unfold cost
  split
  · exact add_nonneg (le_max_right ..) (series_nonneg ..)
  · linarith only [h.ratio,h.Epos,series_call J D E x]

private lemma cost_total (J : ℕ) (D E x : ℝ) :
    ∑ i : Fin 3, cost i J D E x =
      D-E-2*x + 3*series J D E x + put D x := by
  simp [Fin.sum_univ_succ,cost]
  ring

private lemma gain (hp : 0 < p) (h : Params s p D R E m) (J : ℕ) :
    0 < ∑ x ∈ Iic (box s D), mass (energy p) R x *
      ((D - weight (wt p) x) - ∑ i : Fin 3, cost i J D E (weight (xWt p) x)) := by
  let Z := Iic (box s D)
  let μx := mass (energy p) R (σ:=Slot s)
  have hc := series_bound hp h J
  have hf := put_bound hp h
  have hh := swap_balance p s D R
  have he : 0 < ∑ x ∈ Z, μx x * (E/2) :=
    sum_pos (fun _ _ => mul_pos (exp_pos _) (half_pos h.Epos)) ⟨_,mem_Iic.mpr le_rfl⟩
  have hsum := add_pos_of_pos_of_nonneg he (add_nonneg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sub_nonneg.mpr hc)) (sub_nonneg.mpr hf))
  have hs := add_pos_of_pos_of_nonneg hsum (le_of_eq hh.symm)
  unfold Z at hs
  simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib] at hs
  refine lt_of_lt_of_eq hs (sum_congr rfl fun x _ => ?_)
  rw [cost_total]
  unfold μx
  ring


/-- A common cutoff for the two large weight losses and one smaller loss. -/
public theorem budget {u : ℝ} (hp : 0 < p) (h : Params s p D R (u*D) m) (J : ℕ) :
    ∃ L, Budget p s D u 0 L (D/2) ∧
      0 < ∑ x ∈ grid p s D L, ((D - weight (wt p) x) -
        ∑ i : Fin 3, cost i J D (u*D) (weight (xWt p) x)) := by
  let g (x : Exps s) :=
    (D - weight (wt p) x) - ∑ i : Fin 3, cost i J D (u*D) (weight (xWt p) x)
  have hc (x : Exps s) :
      0 ≤ ∑ i : Fin 3, cost i J D (u*D) (weight (xWt p) x) :=
    sum_nonneg fun i _ => cost_nonneg h i J _
  obtain ⟨L,hL⟩ := sublevel h.hR (gain hp h J)
  let L' := min L (s * (D:ℝ))
  have hg' : 0 < ∑ x ∈ grid p s D L', g x := by
    apply hL.trans_le
    change ∑ x ∈ grid p s D L, g x ≤ ∑ x ∈ grid p s D _, g x
    apply sum_le_sum_of_subset_of_nonpos
    · intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
    · intro x hx hnot
      have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
        ⟨(mem_filter.mp hx).1, le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
          (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
      exact sub_nonpos.mpr ((sub_nonpos.mpr hdeg.le).trans (hc x))
  refine ⟨L',⟨h.hE,min_le_right ..,by linarith only [h.hE], le_rfl, ?_⟩,hg'⟩
  apply lt_of_lt_of_le (mul_pos h.Epos hg')
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold g
  rw [zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (hc x)) h.Epos.le

end ABCHeight.Asym
