module

/- Scalar estimates for the asymmetric geometric count. -/
public import AsymLaplace
import all OAI.NumberTheory.ABC.Count.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Asym

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Count.Sharp Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R E m : ℝ}

public structure Params (s p D : ℕ) (R E m : ℝ) : Prop where
  hm : 1000 ≤ m
  heq : (s:ℝ) = m^2
  hs : 2 ≤ s
  scale : R * (7*log m) = D
  hR : 0 < R
  hR1 : 16 ≤ R
  hsmall : R ≤ D/40
  hE : 100 ≤ E
  hEm : E*m = D
  hmesh : ((s:ℝ)+3)*(p:ℝ)^(s-1)/R ≤ 1/(8*s)

public theorem params {M : ℕ} (hp : 0 < p) (hM : 1000 ≤ M) (heq : s = M^2)
    (hD : s^3 * p^(s-1) ≤ D) :
    ∃ R, Params s p D R (1/(M:ℝ)*D) M := by
  have hsm : M ≤ s := heq.symm ▸ (Nat.le_self_pow (by decide : 2 ≠ 0) M)
  have hs : 2 ≤ s := by omega
  have hm : 1000 ≤ (M:ℝ) := by exact_mod_cast hM
  have hm0 : 0 < (M:ℝ) := by linarith
  have hsm' : (M:ℝ) ≤ s := Nat.cast_le.mpr hsm
  have hs' : 0 < (s:ℝ) := by linarith
  have hp' : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
  have heq' : (s:ℝ) = (M:ℝ)^2 := by exact_mod_cast heq
  have hD' : (s:ℝ)^3 * (p:ℝ)^(s-1) ≤ D := by exact_mod_cast hD
  have hDs : (s:ℝ)^3 ≤ D :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hp')).trans hD'
  have hD0 : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hDs
  have hMlog : 6 ≤ log M := by
    rw [le_log_iff_exp_le hm0,show (6:ℝ)=↑(6:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) 6).trans
      (by linarith only [hm])
  have hMlog' : 112 * log M ≤ s := by
    nlinarith only [log_le_sub_one_of_pos hm0,heq',mul_le_mul_of_nonneg_right hm hm0.le,hm]
  have hHpos : 0 < 7 * log M := by linarith only [hMlog]
  let R := (D:ℝ) / (7*log M)
  have hR : 0 < R := div_pos hD0 hHpos
  have hRH : R * (7*log M) = (D:ℝ) := div_mul_cancel₀ _ hHpos.ne'
  have hb : (s:ℝ)*s ≤ D := by
    have h₁ := mul_nonneg (sq_nonneg (s:ℝ)) (show 0 ≤ (s:ℝ)-1 by linarith)
    exact le_trans (by linarith only [h₁]) hDs
  have hE : 100 ≤ (1/(M:ℝ))*D := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm0]
    nlinarith
  refine ⟨R,hm,heq',hs,hRH,hR,?_,?_,hE,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hHpos
    nlinarith
  · linarith only [mul_le_mul_of_nonneg_left hMlog hR.le,hRH,hD0]
  · field_simp
  · rw [div_le_div_iff₀ hR (by positivity : 0 < 8*(s:ℝ))]
    apply le_of_mul_le_mul_right _ hHpos
    have hz : ((s:ℝ)+3)*(7*log M) ≤ (2*s)*(s/16) := by
      exact mul_le_mul (by linarith) (by linarith only [hMlog']) hHpos.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hz
      (show 0 ≤ (p:ℝ)^(s-1)*s*8 by positivity),hD',hRH]

@[expose] public def strike (D : ℝ) (e : ℕ) := if e<2 then 3*D/7 else 4*D/7

namespace Params

public lemma mpos (h : Params s p D R E m) : 0 < m := by linarith only [h.hm]
public lemma Epos (h : Params s p D R E m) : 0 < E := by linarith only [h.hE]
public lemma ratio (h : Params s p D R E m) : 1000 * E ≤ D := by
  linarith only [h.hEm,mul_le_mul_of_nonneg_left h.hm h.Epos.le]
public lemma RD (h : Params s p D R E m) : R ≤ D/8 := by linarith only [h.hR,h.hsmall]

public lemma high3 (h : Params s p D R E m) :
    s * R * exp (-(3*D/7)/R) ≤ R / m := by
  have hm := h.mpos
  have hx : -(3*D/7)/R = -(3*log m) := by
    rw [div_eq_iff h.hR.ne']
    linarith only [h.scale]
  rw [hx,h.heq,exp_neg,show (3:ℝ)=↑(3:ℕ) by norm_num,exp_nat_mul,exp_log hm]
  field_simp
  exact le_rfl

public lemma high4 (h : Params s p D R E m) :
    s * R * exp (-(4*D/7)/R) ≤ R / m^2 := by
  have hm := h.mpos
  have hx : -(4*D/7)/R = -(4*log m) := by
    rw [div_eq_iff h.hR.ne']
    linarith only [h.scale]
  rw [hx,h.heq,exp_neg,show (4:ℝ)=↑(4:ℕ) by norm_num,exp_nat_mul,exp_log hm]
  field_simp
  exact le_rfl

/-- Uniform charge for the lower-tail test at D/4 via the fourth Laplace transform. -/
public lemma low (h : Params s p D R E m) :
    R/4 * exp (4*(D/4+1)/R-1) * (24 * exp (1/4)) ≤ (s:ℝ)^4 * (E/8) := by
  have hm := h.mpos
  have hR := h.hR
  have hx : 4*(D/4+1)/R-1+1/4 ≤ 7*log m-1/2 := by
    rw [← le_sub_iff_add_le, sub_le_iff_le_add,div_le_iff₀ h.hR]
    linarith only [h.scale,h.hR1]
  have h₂ : exp (-(1/2)) ≤ 2/3 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (1/2)]
  calc
    _ = 6*R * exp (4*(D/4+1)/R-1+1/4) := by rw [exp_add];ring
    _ ≤ 6*R * exp (7*log m-1/2) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity)
    _ = 6*R * (m^7 * exp (-(1/2))) := by
      rw [sub_eq_add_neg,exp_add,show (7:ℝ)=↑(7:ℕ) by norm_num,exp_nat_mul,exp_log hm]
    _ ≤ 6*(D/40) * (m^7 * (2/3)) := mul_le_mul
      (mul_le_mul_of_nonneg_left h.hsmall (by norm_num))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity) (by positivity)
    _ ≤ _ := by
      rw [h.heq,← h.hEm]
      linarith only [mul_pos h.Epos (pow_pos hm 8)]


/-- The first two calls only need exponent three, subsequent calls
use exponent four to pay for summing an entire geometric series. -/
public lemma tail (h : Params s p D R E m) (J : ℕ) :
    (∑ e ∈ range J, s * R * exp (-(strike D e+e*(E/2))/R)) ≤ E/8 := by
  let q := exp (-(E/2/R))
  have hm := h.mpos
  have he := h.Epos
  have hR := h.hR
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hmul : q * (E/2/R+1) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) hq.le) ?_
    unfold q
    rw [← exp_add,neg_add_cancel,exp_zero]
  have hineq : 1+2*R/E ≤ m := by
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ he]
    linarith only [h.hsmall,h.hEm,h.ratio,he]
  have hstep : m*q+1 ≤ m := by
    have hu : q*(E/2) ≤ R*(1-q) := by
      have hh := mul_le_mul_of_nonneg_right hmul hR.le
      rw [mul_assoc, add_mul,div_mul_cancel₀ _ hR.ne'] at hh
      linarith only [hh]
    have hz : q ≤ (2*R/E)*(1-q) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      linarith only [hu]
    linarith only [hz,mul_le_mul_of_nonneg_right hineq (sub_nonneg.mpr hq1.le)]
  have hsum (n : ℕ) : ∑ e ∈ range n, q^e ≤ m := by
    induction n with
    | zero => simpa using hm.le
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← sum_mul,pow_zero]
      exact (add_le_add_left (mul_le_mul_of_nonneg_right ih hq.le) _).trans hstep
  have hevery (e : ℕ) :
      s * R * exp (-(strike D e+e*(E/2))/R) ≤
        (if e<2 then R/m else 0) + (R/m^2)*q^e := by
    unfold strike
    split
    · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      refine le_trans ?_ h.high3
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (neg_le_neg (le_add_of_nonneg_right
          (by positivity))) hR.le)) (by positivity)
    · rw [zero_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.high4 (pow_nonneg hq.le e))
      unfold q
      rw [← exp_nat_mul,mul_assoc _ (exp _),← exp_add]
      exact le_of_eq (by congr 2; ring)
  have hearly : (∑ e ∈ range J, if e<2 then R/m else 0) ≤ 2*(R/m) := by
    rw [← sum_filter]
    have hsub : {e ∈ range J | e<2} ⊆ range 2 :=
      fun e he => mem_range.mpr (mem_filter.mp he).2
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)).trans_eq (by simp)
  have hbound : (R/m^2)*m = R/m := by field_simp
  have hb : R/m ≤ E/40 := by
    rw [div_le_iff₀ hm]
    linarith only [h.hsmall,h.hEm]
  refine le_trans (sum_le_sum fun e _ => hevery e) ?_
  rw [sum_add_distrib,← mul_sum]
  have hc := mul_le_mul_of_nonneg_left (hsum J) (show 0 ≤ R/m^2 by positivity)
  rw [hbound] at hc
  linarith only [hc,hearly,hb,he]

end Params

/-- All higher powers fit this shared geometric threshold, and the term
at e=0 pays for a call in the identity for the two large weight tests. -/
@[expose] public def series (J : ℕ) (D E x : ℝ) :=
  ∑ e ∈ range (J+1), max (x-(strike D e+e*(E/2))) 0

@[expose] public def put (D x : ℝ) := max (D/4+1-x) 0

public lemma series_nonneg (J : ℕ) (D E x : ℝ) : 0 ≤ series J D E x :=
  sum_nonneg fun _ _ => le_max_right ..

public lemma series_call (J : ℕ) (D E x : ℝ) : x-3*D/7 ≤ series J D E x := by
  have h := single_le_sum (f:=fun e : ℕ => max (x-(strike D e+e*(E/2))) 0)
      (fun _ _ => le_max_right ..) (mem_range.mpr (Nat.zero_lt_succ J))
  simp only [show strike D 0 = 3*D/7 by simp [strike],Nat.cast_zero,zero_mul,add_zero] at h
  exact (le_max_left ..).trans h

public theorem series_bound (hp : 0 < p) (h : Params s p D R E m) (J : ℕ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x * series J D E (weight (xWt p) x) ≤
      ∑ x ∈ Iic (box s D), mass (energy p) R x * (E/8) := by
  have hh (e : ℕ) := calls (D:=D) hp h.hR h.hs (strike D e+e*(E/2))
  have hc := sum_le_sum (s:=range (J+1)) (fun e _ => hh e)
  rw [sum_comm, sum_comm (s:=range (J+1))] at hc
  simp only [← mul_sum] at hc
  have ht := h.tail (J+1)
  rw [← mul_sum] at ht
  exact hc.trans (sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left ht (exp_pos _).le)

public theorem put_bound (hp : 0 < p) (h : Params s p D R E m) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x * put D (weight (xWt p) x) ≤
      ∑ x ∈ Iic (box s D), mass (energy p) R x * (E/8) := by
  have hh := laplace hp h.hs h.hR h.RD h.hmesh
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.hs)
  have hR := h.hR
  apply le_of_mul_le_mul_left _ (pow_pos hs 4)
  have ht := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ R/4*exp (4*(D/4+1)/R-1))
  refine le_trans ?_ (ht.trans ?_)
  · simp only [mul_sum]
    refine sum_le_sum fun x _ => ?_
    let v := weight (xWt p) x
    have hz : put D v ≤ R/4 * exp (4*(D/4+1)/R-1) * exp (-(4*v/R)) := by
      rw [mul_assoc,← exp_add, show 4*(D/4+1)/R-1+-(4*v/R) = 4*(D/4+1-v)/R-1 by ring]
      have h₀ := mul_le_mul_of_nonneg_left
        (add_one_le_exp (4*(D/4+1-v)/R-1)) hR.le
      rw [sub_add_cancel,mul_div_cancel₀ _ hR.ne'] at h₀
      exact max_le (by linarith only [h₀]) (by positivity)
    have hμ : 0 < mass (energy p) R x := exp_pos _
    unfold v at hz
    linear_combination ((s:ℝ)^4*mass (energy p) R x) * hz
  · rw [← mul_assoc,← sum_mul,mul_left_comm ((s:ℝ)^4),mul_comm _ ((s:ℝ)^4*(E/8))]
    exact mul_le_mul_of_nonneg_right h.low (sum_nonneg fun _ _ => (exp_pos _).le)

end ABCHeight.Asym
