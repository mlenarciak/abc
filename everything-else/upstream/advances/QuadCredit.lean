module

public import QuadMean
import all QuadMean
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

@[expose] public section

def location (s p : ℕ) (R θ : ℝ) (j : Fin 2) :=
  center (univ ×ˢ (univ.filter fun i : Fin s => 0 < i.val))
    (energy' p θ) (side p j) R

def penalty (p D : ℕ) (R θ : ℝ) (j : Fin 2) (x : Exps s) :=
  (weight (side p j) x - location s p R θ j + D/16)^2

def credit (p D : ℕ) (E R θ : ℝ) (x : Exps s) :=
  E * (1-(penalty p D R θ 0 x+penalty p D R θ 1 x)/(13*D/64)^2)

end

public lemma credit_le (x : Exps s) (hE : 0 ≤ E) : credit p D E R θ x ≤ E := by
  refine mul_le_of_le_one_right hE (sub_le_self _ ?_)
  unfold penalty
  positivity

public lemma credit_nonpos (hp : 0 < p) (h : Params s p D k R E m t α θ)
    {x : Exps s} (j : Fin 2) (hj : 4*D ≤ 9 * weight (side p j) x) :
    credit p D E R θ x ≤ 0 := by
  have hD : 0 < (D:ℝ) := h.hEm ▸ mul_pos h.Epos h.mpos
  have hc : location s p R θ j ≤ 3*(D:ℝ)/10 :=
    center_upper hp h j _ (fun _ => le_rfl)
  have hu : (13*(D:ℝ)/64)^2 ≤ penalty p D R θ j x := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hj,hc,hD]) 2
  refine mul_nonpos_of_nonneg_of_nonpos h.Epos.le (sub_nonpos.mpr
    ((one_le_div (by positivity : 0 < (13*(D:ℝ)/64)^2)).mpr ?_))
  have hz (i : Fin 2) : 0 ≤ penalty p D R θ i x := sq_nonneg _
  have hx : j=0 ∨ j=1 := by omega
  rcases hx with rfl|rfl
  · exact hu.trans (le_add_of_nonneg_right (hz 1))
  · exact hu.trans (le_add_of_nonneg_left (hz 0))

private lemma penalty_bound (hp : 0 < p) (h : Params s p D k R E m t α θ) (j : Fin 2) :
    ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * penalty p D R θ j x ≤
      (∑ x ∈ Iic (box s D), mass (energy' p θ) R x) * ((3/320+1/256)*(D:ℝ)^2) := by
  have hc := center_upper hp h j _ (fun _ => le_rfl)
  have hw (i : Slot s) : 0 ≤ side p j i := by
    unfold side
    split;exact Witt.wt_nonneg p i;exact le_rfl
  have he (i : Slot s) (hi : i ∈ both s) : 0 < energy' p θ i :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) (h.hlo i (mem_both.mp hi))
  have hb (i : Slot s) (hi : i ∈ both s) (hj : 0 < side p j i) :
      center (both s) (energy' p θ) (side p j) R ≤ box s D i * side p j i := by
    have hu : 1 ≤ (p:ℝ)^i.2.val := one_le_pow₀ (Nat.one_le_cast.mpr hp)
    rw [box_apply,ite_eq_right (mem_both.mp hi).ne',Nat.cast_mul]
    unfold side at hj ⊢
    split at hj
    · rename_i h'
      rw [ite_eq_left h']
      have hs : 1 ≤ (s:ℝ) := Nat.one_le_cast.mpr (by have := h.hs;omega)
      have hw : 1 ≤ wt p i := hu
      exact hc.trans (le_trans (by linarith only [(Nat.cast_nonneg D : (0:ℝ) ≤ D)])
        (le_trans (le_mul_of_one_le_left (Nat.cast_nonneg D) hs)
          (le_mul_of_one_le_right (by positivity) hw)))
    · exact (lt_irrefl _ hj).elim
  have hvar := Tilt.variance (support_box (D:=D)) h.hR he hw hb
  have hmean := Tilt.mean (support_box (D:=D)) h.hR he hw
  have hh := add_nonpos hvar (mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (D:ℝ)/8) hmean)
  rw [mul_sum,←sum_add_distrib] at hh
  rw [sum_mul,←sub_nonpos,←sum_sub_distrib]
  refine le_trans ?_ hh
  refine sum_le_sum fun x _ => ?_
  have hloc : location s p R θ j = center (both s) (energy' p θ) (side p j) R := rfl
  rw [penalty,hloc]
  have hμ : 0 < mass (energy' p θ) R x := exp_pos _
  linear_combination (mass (energy' p θ) R x) * proxy hp h j

public lemma credit_mean (hp : 0 < p) (h : Params s p D k R E m t α θ) :
    ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * (7*E/20) ≤
      ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * credit p D E R θ x := by
  have hh := add_le_add (penalty_bound hp h 0) (penalty_bound hp h 1)
  have hD : 0 < (D:ℝ) := h.hEm ▸ mul_pos h.Epos h.mpos
  have hE := h.Epos
  have hp' : 0 ≤ ∑ x ∈ Iic (box s D), mass (energy' p θ) R x :=
    sum_nonneg fun _ _ => (exp_pos _).le

  have he :
      ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * credit p D E R θ x =
        E*((∑ x ∈ Iic (box s D), mass (energy' p θ) R x) -
          ((∑ x ∈ Iic (box s D), mass (energy' p θ) R x * penalty p D R θ 0 x) +
           (∑ x ∈ Iic (box s D), mass (energy' p θ) R x * penalty p D R θ 1 x)) /
           (13*D/64)^2) := by
    rw [← sum_add_distrib,sum_div,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun x _ => by unfold credit;ring
  rw [he,← sum_mul]
  field_simp
  linarith only [hh,mul_nonneg hp' (sq_nonneg (D:ℝ))]

#print axioms credit_mean
end ABCHeight.Quad
