module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The stop-loss criterion uses both a put and a series of calls. -/

public import ShiftRates
import all ShiftRates
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Shift

open OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Tilt Finset
open Finsupp (weight)

variable {s p D : ℕ} {R E ε : ℝ}

/-- The truncated mean can lose only a small fraction of E.
Use the finite-box summation by parts with a line vanishing at sD. -/
lemma mean_floor (hp : 0 < p) (hR : 0 < R) (hE : R ≤ E) (hD : E ≤ D)
    (hs : 10000 ≤ s) (hRH : R * H s = D/2 - 5/2*E)
    (hround : 10000 * (s * (p:ℝ)^(s-1)) ≤ E) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      (D/2 - 5/2*E - E/1000 - weight (xWt p) x) ≤ 0 := by
  let M := center (both s) (energy p) (xWt p) R
  let V := varianceProxy (both s) (energy p) (xWt p) R
  have he := hR.trans_le hE
  have hD' := he.trans_le hD
  have hM : M ≤ D/2 - 5/2*E := hRH ▸ center_upper hp hR
  have hm : D/2 - 5/2*E ≤ M + E/10000 := calc
    _ = R * H s := hRH.symm
    _ ≤ M + s * (p:ℝ)^(s-1) := center_lower hp hR
    _ ≤ _ := by linarith only [hround]
  have hs' : (10000:ℝ) ≤ s := by exact_mod_cast hs
  have hk : 9999 * D ≤ s * (D:ℝ) - M := by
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

@[expose] public def cost (J : ℕ) (E x : ℝ) :=
  max (-x-1167/1000*E) 0 + ∑ e ∈ Icc 2 J, max (x+4/3*E-33/200*E*e) 0 / e

lemma cost_nonneg (J : ℕ) (E x : ℝ) : 0 ≤ cost J E x := by
  unfold cost
  exact add_nonneg (le_max_right ..) (sum_nonneg fun _ _ =>
    div_nonneg (le_max_right ..) (Nat.cast_nonneg _))

lemma cost_bound (hp : 0 < p) (hR : 0 < R) (hE : R ≤ E) (hD : E ≤ D)
    (hs : 10000 ≤ s) (hRH : R * H s = D/2 - 5/2*E)
    (hround : 10000 * (s * (p:ℝ)^(s-1)) ≤ E) (J : ℕ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x *
      cost J E (weight (xWt p) x - D/2) ≤
    ∑ x ∈ Iic (box s D), mass (energy p) R x * (16665/10000 * E) := by
  let Z := Iic (box s D)
  let μx : Exps s → ℝ := mass (energy p) R
  let X (x : Exps s) := weight (xWt p) x
  have hμ : ∀ x : Exps s, 0 ≤ μx x := fun _ => (Real.exp_pos _).le
  have he := hR.trans_le hE
  have hput :
      ∑ x ∈ Z, μx x * max (-(X x - D/2) - 1167/1000*E) 0 ≤
      ∑ x ∈ Z, μx x * (14835/10000 * E) := by
    have hh := calls (D:=D) hp hR (by omega : 2 ≤ s) (R*H s+1333/1000*E)
    have hm := mean_floor hp hR hE hD hs hRH hround
    have hs0 := add_le_add hh hm
    rw [add_zero, ← sum_add_distrib] at hs0
    have hsum := add_le_add_left hs0 (∑ x ∈ Z, μx x * (1334/1000 * E))
    rw [← sum_add_distrib, ← sum_add_distrib] at hsum
    refine le_trans ?_ (hsum.trans ?_)
    · refine sum_le_sum fun x _ => ?_
      change μx x * _ ≤ μx x * max (X x - _) 0 + μx x * (_ - X x) + μx x * _
      rw [← mul_add, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hμ x)
      exact max_le (by linarith only [hRH, le_max_right (X x - (R*H s+1333/1000*E)) (0:ℝ), he])
        (by linarith only [hRH, le_max_left (X x - (R*H s+1333/1000*E)) (0:ℝ), he])
    · refine sum_le_sum fun x _ => ?_
      change μx x * _ + μx x * _ ≤ μx x * _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hμ x)
      linarith only [one_factor (by omega : 128 ≤ s) hR hE, he]
  have hc (e : ℕ) :
      ∑ x ∈ Z, μx x * (max (X x - D/2 + 4/3*E - 33/200*E*e) 0 / e) ≤
      ∑ x ∈ Z, μx x * (1763/10000 * E * ((106/125)^e / e)) := by
    have hh := calls (D:=D) hp hR (by omega : 2 ≤ s) (R*H s+7/6*E+33/200*E*e)
    refine le_trans ?_ ((div_le_div_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) e)).trans ?_)
    · rw [sum_div]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_div_assoc, hRH, sub_add_eq_sub_sub]
      change μx x * _ / _ ≤ μx x * max (X x - _ - _) 0 / _
      apply le_of_eq
      congr 4
      ring
    · rw [sum_div]
      refine sum_le_sum fun x _ => ?_
      rw [mul_div_assoc, ← mul_div_assoc _ ((106/125:ℝ)^e)]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (tail_factor (by omega : 128 ≤ s) hR hE e) (Nat.cast_nonneg e)) (hμ x)
  have hc' := sum_le_sum (s:=Icc 2 J) (fun e _ => hc e)
  rw [sum_comm, sum_comm (s:=Icc 2 J)] at hc'
  have hl := add_le_add hput hc'
  rw [← sum_add_distrib, ← sum_add_distrib] at hl
  refine le_trans ?_ (hl.trans ?_)
  · refine sum_le_sum fun x _ => ?_
    rw [cost, mul_add, mul_sum]
  · refine sum_le_sum fun x _ => ?_
    rw [← mul_sum, ← mul_add, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hμ x)
    linarith only [mul_le_mul_of_nonneg_left (geometric_tail J) he.le, he]

public lemma sizeBounds (hs : 10000 ≤ s) (hε : 0 < ε)
    (hscale : 1/2 ≤ ε * (Real.log s + 3073/1000)) : 100 ≤ ε * s ∧ 1600 ≤ s := by
  have hs' : 10000 ≤ (s : ℝ) := by exact_mod_cast hs
  have h8 : 1600 ≤ Real.exp 8 := by
    rw [show (8:ℝ) = (8:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (1600 : ℝ) ≤ 2.7182818283^8).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8)
  have he : 1600 * (Real.log s - 8 + 1) ≤ s := by
    have := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log s - 8))
      (by norm_num : (0:ℝ) ≤ 1600)).trans
        (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le)
    rwa [← Real.exp_add, add_sub_cancel, Real.exp_log (by positivity)] at this
  have hlog : Real.log s + 3073/1000 ≤ s/200 := by linarith only [he,hs']
  exact ⟨by linarith only [hscale, mul_le_mul_of_nonneg_left hlog hε.le], by omega⟩

/-- A single energy sublevel meets the three-system criterion.
It is enough to sum the cost up to any fixed finite cutoff J. -/
public theorem budget (hp : 0 < p) (hs : 10000 ≤ s)
    (hε : 0 < ε) (hε' : ε ≤ 1/16) (hscale : 1/2 ≤ ε * (Real.log s + 3073/1000))
    (hD : s^3 * p^(s-1) ≤ D) (J : ℕ) :
    10000 ≤ ε*D ∧ ∃ L, Budget p s D ε 0 L (D/2) ∧
      0 < ∑ x ∈ grid p s D L, ((D - weight (wt p) x) -
        3 * cost J (ε * D) (weight (xWt p) x - D/2)) := by
  obtain ⟨hmin, hs0⟩ := sizeBounds hs hε hscale
  have hs' : 1 < (s : ℝ) := by exact_mod_cast (show 1 < s by omega)
  have hp' : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround : 10000 * (s * (p:ℝ)^(s-1)) ≤ ε * D := by
    have hDr : (s:ℝ)^3 * (p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    have hs100 : (100:ℝ) ≤ s := by exact_mod_cast le_trans (by decide : 100 ≤ 1600) hs0
    linear_combination ((s:ℝ)^2 * (p:ℝ)^(s-1)) * hmin + ε * hDr +
      (100 * s * (p:ℝ)^(s-1)) * hs100
  have hbig : 10000 ≤ ε * D := by
    have hs10 : (10:ℝ) ≤ s := by exact_mod_cast le_trans (by decide : 10 ≤ 1600) hs0
    have h10 := hs10.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp' (n:=s-1)))
    linarith only [h10, hround]
  have hH : 0 < H s := (Real.log_pos hs').trans_le (log_le_H (by omega : 2 ≤ s))
  let R := (1/2 - 5/2*ε) * D / H s
  have hR : 0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH : R * H s = (1/2 - 5/2*ε) * D := div_mul_cancel₀ _ hH.ne'
  have hεD := mul_pos hε hD'
  have hsmall : R ≤ ε * D := by
    apply le_of_mul_le_mul_right _ hH
    have ht := harmonic_margin (by omega : 128 ≤ s)
    linarith only [hRH, mul_le_mul_of_nonneg_right hscale hD'.le,
      mul_le_mul_of_nonneg_left ht hεD.le]
  have hED : ε * D ≤ (D:ℝ) := by linarith only [mul_le_mul_of_nonneg_right hε' hD'.le, hD']
  have hc := cost_bound hp hR hsmall hED hs (hRH.trans (by ring)) hround J
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice] at hm
  let g (x : Exps s) :=
    (D - weight (wt p) x) - 3 * cost J (ε*D) (weight (xWt p) x - D/2)
  have hg : 0 < ∑ x ∈ Iic (box s D), mass (energy p) R x * g x := by
    have hu := center_upper (p:=p) (s:=s) hp hR
    rw [hRH] at hu
    have herr := add_nonpos hm (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 3)
      (sub_nonpos.mpr hc))
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_, mem_Iic.mpr le_rfl⟩
    intro x _
    have hmx : 0 < mass (energy p) R x := Real.exp_pos _
    unfold g
    linarith only [mul_le_mul_of_nonneg_left hu hmx.le, mul_pos hmx hεD]
  obtain ⟨L, hL⟩ := Tilt.sublevel hR hg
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
      exact sub_nonpos.mpr ((sub_nonpos.mpr hdeg.le).trans (mul_nonneg (by norm_num)
        (cost_nonneg ..)))
  refine ⟨hbig,L',⟨by linarith only [hbig], min_le_right .., by linarith only [hεD], le_rfl, ?_⟩,
    hg'⟩
  apply lt_of_lt_of_le (mul_pos hεD hg')
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold g
  rw [zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (by norm_num) (cost_nonneg ..))) hεD.le

end OAI.NumberTheory.ABC.Count.Shift
