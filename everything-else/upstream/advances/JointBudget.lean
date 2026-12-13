module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The stop-loss criterion uses both a put and a series of calls. -/

public import JointRates
public import JointGood
public import JointRaw
public import JointCredit
import all JointRaw
import all JointCredit
import all JointHigher
import all JointLaw
import all JointGood

import all JointRates
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Tilt Finset
open Maximum (curve)
open Finsupp (weight)

variable {s p D : ℕ} {R E ε : ℝ}

@[expose] public def cost (J : ℕ) (E x z : ℝ) :=
  max (min (-x-108998/100000*E) (-z)) 0 + 1 +
    ∑ e ∈ Icc 2 J, min (max (x+1280/1000*E-190/1000*E*e) 0 / e)
      (max (1.09*E-(z-x)) 0)

lemma cost_nonneg (J : ℕ) (E x z : ℝ) : 0 ≤ cost J E x z := by
  unfold cost
  exact add_nonneg (add_nonneg (le_max_right ..) zero_le_one) (sum_nonneg fun _ _ =>
    le_min (div_nonneg (le_max_right ..) (Nat.cast_nonneg _)) (le_max_right ..))

lemma credit_scale (hE : 0 < E) (x z : ℝ) (e : ℕ) :
    E * credit e (x/E) ((z-x)/E) =
      max (x+1280/1000*E-190/1000*E*e) 0 / e -
      min (max (x+1280/1000*E-190/1000*E*e) 0 / e) (max (1.09*E-(z-x)) 0) := by
  have hh (A B : ℝ) : A-min A B = max (A-B) 0 := by
    rcases le_total A B with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  rw [credit,bill,mul_max_of_nonneg _ _ hE.le,mul_zero,mul_sub,← mul_div_assoc,
      mul_max_of_nonneg _ _ hE.le,mul_zero,mul_max_of_nonneg _ _ hE.le,mul_zero,
      mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ hE.ne',mul_div_cancel₀ _ hE.ne',hh]
  rw [show E*1.28=1280/1000*E by ring,
    show E*(0.19*e)=190/1000*E*e by ring, mul_comm E (1.09:ℝ)]

lemma first_scale (hE : 0 < E) (x z : ℝ) :
    E * first 1.08998 (x/E) ((z-x)/E) = max z 0 +
      3 * (max (-x-108998/100000*E) 0 - max (min (-x-108998/100000*E) (-z)) 0) := by
  rw [first,← add_div,add_sub_cancel,mul_add,mul_max_of_nonneg _ _ hE.le,
    mul_div_cancel₀ _ hE.ne',mul_zero,mul_left_comm E (3:ℝ),mul_sub,
    mul_max_of_nonneg _ _ hE.le,mul_zero,mul_max_of_nonneg _ _ hE.le,mul_zero,
    mul_min_of_nonneg _ _ hE.le,mul_sub E,mul_neg,mul_div_cancel₀ _ hE.ne',
    mul_neg,mul_div_cancel₀ _ hE.ne',show E*1.08998=108998/100000*E by ring]

lemma pointwise (x z E : ℝ) (hE : 100000 ≤ E) (J : ℕ) :
    -z - 4.42*E -3*(raw J E x - 149587/100000*E) +
      (E*gain J (x/E) ((z-x)/E) - E*0.07069) <
          max (-z) 0 - 3*cost J E x z := by
  have he : 0 < E := by linarith
  have hz : max z 0-z=max (-z) 0 := by
    rcases le_total z 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)];ring
  unfold gain
  rw [mul_add,first_scale he,mul_left_comm E (3:ℝ),mul_sum]
  simp only [credit_scale he,sum_sub_distrib]
  unfold raw cost
  linarith only [hz,hE]

lemma sublevel (hp : 2 ≤ p) (hR : 0 < R) (hD : R ≤ D)
    (hs : 10^10 ≤ s) (hRH : R * H s = D/2 - 2.21*R)
    (hround : 100000 * (s * (p:ℝ)^(s-1)) ≤ R) (hbig : 100000 ≤ R) (J : ℕ) (hJ : 17 ≤ J) :
    ∃ L, L ≤ s*(D:ℝ) ∧
      0 < ∑ x ∈ OAI.NumberTheory.ABC.Count.grid p s D L, (max ((D:ℝ)-weight (wt p) x) 0 -
        3*cost J R (weight (xWt p) x - D/2) (weight (wt p) x - D)) := by
  have hp0 : 0 < p := by omega
  have hc := raw_bound hp0 hR le_rfl hD (by omega : 100000 ≤ s) hRH hround J
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp0) (wt_nonneg (p:=p) (s:=s))
  rw [center_twice] at hm
  have hu := center_upper (p:=p) (s:=s) hp0 hR
  rw [hRH] at hu
  have hv := gain_floor (good hp hR hs hRH hround) hJ
  have hv' : 0 ≤ ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (R * gain J ((weight (xWt p) x - D/2)/R)
        ((weight (wt p) x-D-(weight (xWt p) x-D/2))/R) - R*0.07069) := by
    have hh := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hv hR.le)
    rw [avg_eq,← mul_div_assoc,div_sub' total_pos.ne'] at hh
    rw [le_div_iff₀ total_pos,zero_mul] at hh
    have hw := hh
    rw [total,mul_sum, sum_mul, ← sum_sub_distrib] at hw
    refine le_trans hw (sum_le_sum fun x _ => ?_)
    unfold X Y
    rw [show weight (wt p) x-D-(weight (xWt p) x-D/2)=
      weight (wt p) x-weight (xWt p) x-D/2 by ring]
    exact le_of_eq (by ring)
  let g (x : Exps s) :=
    max ((D:ℝ)-weight (wt p) x) 0 -
        3*cost J R (weight (xWt p) x - D/2) (weight (wt p) x - D)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have hh := add_nonneg (add_nonneg (neg_nonneg.mpr hm)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sub_nonneg.mpr hc)))
      hv'
    rw [← sum_neg_distrib,← sum_sub_distrib,mul_sum,
      ← sum_add_distrib,← sum_add_distrib] at hh
    refine lt_of_le_of_lt hh (sum_lt_sum_of_nonempty ⟨_,mem_Iic.mpr le_rfl⟩ ?_)
    intro x _
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    have hz := mul_lt_mul_of_pos_left
      (pointwise (weight (xWt p) x-D/2) (weight (wt p) x-D) R hbig J) hmx
    rw [neg_sub] at hz
    unfold g
    linarith only [hz,mul_le_mul_of_nonneg_left hu hmx.le]
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s*(D:ℝ)),min_le_right ..,hL.trans_le ?_⟩
  apply sum_le_sum_of_subset_of_nonpos
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (le_min_iff.mp (mem_filter.mp hx).2).1⟩
  · intro x hx hnot
    have hdeg : D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
      ⟨(mem_filter.mp hx).1, le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
    unfold g
    rw [max_eq_right (sub_nonpos.mpr hdeg.le)]
    exact sub_nonpos.mpr (mul_nonneg (by norm_num) (cost_nonneg ..))

end OAI.NumberTheory.ABC.Count.Joint
