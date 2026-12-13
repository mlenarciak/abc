module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The stop-loss criterion uses both a put and a series of calls. -/

public import JointRates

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

/-- The truncated mean can lose only a small fraction of E.
Use the finite-box summation by parts with a line vanishing at sD. -/
lemma mean_floor (hp : 0 < p) (hR : 0 < R) (hE : R ≤ E) (hD : E ≤ D)
    (hs : 100000 ≤ s) (hRH : R * H s = D/2 - 2.21*E)
    (hround : 100000 * (s * (p:ℝ)^(s-1)) ≤ E) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (D/2 - 2.21*E - E/10000 - weight (xWt p) x) ≤ 0 := by
  let M := center (both s) (energy p) (xWt p) R
  let V := varianceProxy (both s) (energy p) (xWt p) R
  have he := hR.trans_le hE
  have hD' := he.trans_le hD
  have hM : M ≤ D/2 - 2.21*E := hRH ▸ center_upper hp hR
  have hm : D/2 - 2.21*E ≤ M + E/100000 := calc
    _ = R * H s := hRH.symm
    _ ≤ M + s * (p:ℝ)^(s-1) := center_lower hp hR
    _ ≤ _ := by linarith only [hround]
  have hs' : (100000:ℝ) ≤ s := by exact_mod_cast hs
  have hk : 99999 * D ≤ s * (D:ℝ) - M := by
    linarith only [mul_le_mul_of_nonneg_right hs' hD'.le, hM, he, hD']
  have hv : V ≤ 6 * E * D := by
    refine le_trans (variance_upper hp hR) ?_
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hE (hE.trans hD) hR.le he.le) (by norm_num)
  let f (x : Exps s) := weight (xWt p) x - s * (D:ℝ)
  have htop (i : Slot s) (hi : i ∈ both s) (hw : 0 < xWt p i)
      (x : Exps s) (hx : box s D i < x i) : 0 ≤ f x := by
    have hwi : 1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hw
    rw [box_apply, ite_eq_right (mem_both.mp hi).ne'] at hx
    unfold f
    rw [Finsupp.weight_apply, sub_nonneg]
    simp only [Finsupp.sum, nsmul_eq_mul]
    refine le_trans (b := (x i:ℝ)) (by exact_mod_cast hx.le)
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hwi).trans ?_)
    refine single_le_sum (f:=fun i => (x i:ℝ)*xWt p i) (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (xWt_nonneg j)) ?_
    exact Finsupp.mem_support_iff.mpr (by omega)
  have hst := Tilt.stein support_box hR (energy_pos hp) xWt_nonneg f zero_le_one
    (by intro i x; simp only [f, map_add, Finsupp.weight_single, one_smul, one_mul]; ring) htop
  have hk' : 0 < s * (D:ℝ) - M := by linarith only [hk, hD']
  apply nonpos_of_mul_nonpos_right _ hk'
  rw [mul_sum]
  refine le_trans ?_ hst
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change _ ≤ (weight (xWt p) x - M) * (weight (xWt p) x - s * D) - 1 * V
  linarith only [sq_nonneg (weight (xWt p) x - M), hv,
    mul_le_mul_of_nonneg_left hm hk'.le, mul_le_mul_of_nonneg_right hk he.le,
    mul_pos he hD']

@[expose] public def raw (J : ℕ) (E x : ℝ) :=
  max (-x-108998/100000*E) 0 + ∑ e ∈ Icc 2 J, max (x+1280/1000*E-190/1000*E*e) 0 / e

lemma raw_nonneg (J : ℕ) (E x : ℝ) : 0 ≤ raw J E x := by
  unfold raw
  exact add_nonneg (le_max_right ..) (sum_nonneg fun _ _ =>
    div_nonneg (le_max_right ..) (Nat.cast_nonneg _))

lemma raw_bound (hp : 0 < p) (hR : 0 < R) (hE : R ≤ E) (hD : E ≤ D)
    (hs : 100000 ≤ s) (hRH : R * H s = D/2 - 2.21*E)
    (hround : 100000 * (s * (p:ℝ)^(s-1)) ≤ E) (J : ℕ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      raw J E (weight (xWt p) x - D/2) ≤
    ∑ x ∈ Iic (box s D), mass (energy p) R x * (149587/100000 * E) := by
  let Z := Iic (box s D)
  let μx : Exps s → ℝ := mass (energy p) R
  let X (x : Exps s) := weight (xWt p) x
  have hμ : ∀ x : Exps s, 0 ≤ μx x := fun _ => (Real.exp_pos _).le
  have he := hR.trans_le hE
  let C (x : Exps s) (e : ℕ) := max (X x-D/2+1280/1000*E-190/1000*E*e) 0 / e
  have hc (e : ℕ) (he : 0 < e) :
      ∑ x ∈ Z, μx x * C x e ≤
      ∑ x ∈ Z, μx x * (E * (curve (22166/100000*(82697/100000)^e) / e)) := by
    have hh := call2 hp hR hE (by omega : 10000 ≤ s) hRH e he
    refine le_trans ?_ ((div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) e)).trans ?_)
    · rw [sum_div]
      refine sum_le_sum fun x _ => ?_
      unfold C
      rw [← mul_div_assoc]
    · rw [sum_div]
      refine sum_le_sum fun x _ => ?_
      rw [mul_div_assoc,mul_div_assoc]
  have hc' := sum_le_sum (s:=Icc 1 (max 16 J)) (fun e he => hc e (mem_Icc.mp he).1)
  rw [sum_comm, sum_comm (s:=Icc 1 (max 16 J))] at hc'
  have hm := mean_floor hp hR hE hD hs hRH hround
  have ht := add_le_add hc' hm
  rw [add_zero,← sum_add_distrib] at ht
  have hl := add_le_add_left ht (∑ x ∈ Z, μx x * (112012/100000 * E))
  rw [← sum_add_distrib,← sum_add_distrib] at hl
  refine le_trans ?_ (hl.trans ?_)
  · refine sum_le_sum fun x _ => ?_
    change μx x * _ ≤ (∑ e ∈ _, μx x * C x e) + μx x * _ + μx x * _
    rw [← mul_sum, ← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hμ x)
    have h₁ : ∑ e ∈ Icc 1 (max 16 J), C x e =
        C x 1 + ∑ e ∈ Icc 2 (max 16 J), C x e := by
      rw [show Icc 1 (max 16 J) = insert 1 (Icc 2 (max 16 J)) by ext; simp; omega,
        sum_insert (by simp)]
    have h₂ : ∑ e ∈ Icc 2 J, C x e ≤ ∑ e ∈ Icc 2 (max 16 J), C x e :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (le_max_right ..))
        (fun _ _ _ => div_nonneg (le_max_right ..) (Nat.cast_nonneg _))
    rw [h₁]
    change max (-(X x-D/2)-108998/100000*E) 0 + ∑ e ∈ Icc 2 J, C x e ≤
      C x 1 + _ + (D/2 - 2.21*E - E/10000 - X x) + _
    have hc1 : C x 1 = max (X x-D/2+1090/1000*E) 0 := by
      unfold C
      rw [Nat.cast_one,div_one]; congr 1;ring
    rw [hc1]
    rw [← max_add_add_right]
    apply max_le <;> linarith only [h₂,he,le_max_left (X x-D/2+1090/1000*E) (0:ℝ),
      le_max_right (X x-D/2+1090/1000*E) (0:ℝ)]
  · refine sum_le_sum fun x _ => ?_
    rw [← mul_sum, ← mul_add, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hμ x)
    linarith only [mul_le_mul_of_nonneg_left (curve_sum (le_max_left 16 J)) he.le,he]

end OAI.NumberTheory.ABC.Count.Joint
