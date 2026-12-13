module
public import JointLaw
import all JointLaw
public import MaximumRates
import all MaximumRates
public import ReverseLaw
import all MaximumLaw
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

open OAI.NumberTheory.ABC.Count.Reverse
open Maximum

lemma tail_lower (n : ℕ) {u v : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hu' : v ≤ n * exp (-u/R)) (hR : 0 < R) :
    v - v^2/2 ≤ tail n R (-u) := by
  let a := exp (-u/R)
  have ha : 0 < a := exp_pos _
  have ha' : a ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)
  have h : (1-a)^n ≤ exp (-v) := by
    have hh : 1-a ≤ exp (-a) := by linarith only [add_one_le_exp (-a)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr ha') hh n).trans ?_
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by change v ≤ n*a at hu'; linarith)
  have h₁ : exp (-v) ≤ 1-v+v^2/2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ht : 1+v+v^2/2 ≤ exp v := by linarith only [quadratic_le_exp_of_nonneg hv]
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1-v+v^2/2 by
      linarith only [sq_nonneg (v-1)]),sq_nonneg (v^2)]
  unfold tail
  rw [max_eq_left (sub_nonneg.mpr ha')]
  change v-v^2/2 ≤ 1-(1-a)^n
  linarith only [h,h₁]

lemma e3 : exp 3 ≤ 2.7182818286^3 := by
  rw [show (3:ℝ)=↑(3:ℕ)*1 by norm_num, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _

lemma e4 : exp 4 ≤ 2.7182818286^4 := by
  rw [show (4:ℝ)=↑(4:ℕ)*1 by norm_num, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _

lemma b1 : 0.06126 ≤ exp (-2.7921) := by
  have hh := exp_floor (0.2079/8) (by norm_num) 8
  rw [show (↑(8:ℕ):ℝ)*(0.2079/8)=0.2079 by norm_num] at hh
  have hx : exp (-2.7921)*exp 3=exp (0.2079) := by rw [← exp_add]; norm_num
  linarith only [hx,hh,mul_le_mul_of_nonneg_left e3 (exp_pos (-2.7921)).le]

lemma b2 : 0.02051 ≤ exp (-3.8821) := by
  have hh := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1179)
  have hx : exp (-3.8821)*exp 4=exp (0.1179) := by rw [← exp_add]; norm_num
  linarith only [hx,hh,mul_le_mul_of_nonneg_left e4 (exp_pos (-3.8821)).le]

lemma e109 : exp 1.09 ≤ 3 := by
  have hh := exp_floor (1.91/16) (by norm_num) 16
  rw [show (↑(16:ℕ):ℝ)*(1.91/16)=1.91 by norm_num] at hh
  have hx : exp 1.09*exp 1.91=exp 3 := by rw [← exp_add]; norm_num
  linarith only [hx,e3,mul_le_mul_of_nonneg_left hh (exp_pos 1.09).le]

lemma e8 : 0.0003 ≤ exp (-8) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),show (8:ℝ) = 4+4 by norm_num, exp_add]
  linarith only [mul_self_le_mul_self (exp_pos _).le e4]

lemma b3 : exp (-1.6968) ≤ 0.184 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh := exp_floor (1.6968/16) (by norm_num) 16
  rw [show (↑(16:ℕ):ℝ)*(1.6968/16)=1.6968 by norm_num] at hh
  linarith only [hh]

lemma lower_at (hp : 2 ≤ p) (hR : 0 < R) (hs : 10^10 ≤ s)
    (hRH : R * H s = D/2 - 2.21*R)
    (hround : 100000 * (s * (p:ℝ)^(s-1)) ≤ R)
    {k q w v : ℝ} (hk : 0 < k) (hk' : k ≤ 1)
    (hq : exp (-v) ≤ q) (hkw : -1.09 ≤ w+v)
    (hbase : k + 0.00001 ≤ exp (-2.7921-w)) (hv : v ≤ 8) :
    (k-k^2*q/2-0.00001) * exp (-v) ≤ avg p s D R (fun x _ => hit (w+v) x) := by
  have hs' : 10^10 ≤ (s:ℝ) := by exact_mod_cast hs
  have hs0 : 0 < (s:ℝ) := by linarith
  have hh := harmonic_upper (by omega : 2 ≤ s)
  have hH : 0 < H s := (log_pos (show 1 < (s:ℝ) by linarith)).trans_le
    (log_le_H (by omega : 2 ≤ s))
  have hd : R ≤ D := by linarith only [hRH,mul_pos hR hH,hR]
  let A := D/2 + (w+v)*R
  let u := A + s*(p:ℝ)^(s-1)
  have hu : 0 ≤ u := by
    unfold u A
    linarith only [mul_le_mul_of_nonneg_right hkw hR.le,hR,hRH,mul_pos hR hH,
      show 0 ≤ s*(p:ℝ)^(s-1) by positivity]
  have hl : (k + 0.00001)*exp (-v) ≤ s*exp (-u/R) := by
    rw [← exp_log hs0,← exp_add]
    refine (mul_le_mul_of_nonneg_right hbase (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    have h : -2.7921-w-v-log s ≤ -u/R := by
      rw [le_div_iff₀ hR]
      unfold u A
      linarith only [hRH,hround,hR,mul_le_mul_of_nonneg_left hh hR.le]
    linarith only [h]
  have hl' : k*exp (-v) ≤ ((s-1:ℕ):ℝ)*exp (-u/R) := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    have ha := mul_le_mul_of_nonneg_right hs' (exp_pos (-u/R)).le
    linarith only [hl,ha,exp_pos (-v),mul_le_mul_of_nonneg_right hk' (exp_pos (-v)).le]
  have hb : 1/(s:ℝ) ≤ 0.00001*exp (-v) := by
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10^10) hs',
      e8,exp_le_exp.mpr (neg_le_neg hv)]
  conv => lhs; rw [← avg_const (p:=p) (s:=s) (D:=D) (R:=R) ((k-k^2*q/2-0.00001) * exp (-v))]
  rw [avg_eq,avg_eq]
  apply div_le_div_of_nonneg_right _ total_pos.le
  refine le_trans ?_ ((lower hp hR hd (by omega : 2 ≤ s) A).trans ?_)
  · refine sum_le_sum fun x _ => ?_
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [show -A-(s:ℝ)*p^(s-1) = -u by unfold u;ring]
    linarith only [tail_lower (s-1) (show 0 ≤ k*exp (-v) by positivity) hu hl' hR,
      hb,mul_le_mul_of_nonneg_left hq (show 0 ≤ k^2*exp (-v) by positivity)]
  · refine sum_le_sum fun x _ => ?_
    unfold hit X
    simp only [le_div_iff₀ hR, le_sub_iff_add_le, add_comm _ ((D:ℝ)/2), A, le_refl]

lemma good (hp : 2 ≤ p) (hR : 0 < R) (hs : 10^10 ≤ s)
    (hRH : R * H s = D/2 - 2.21*R)
    (hround : 100000 * (s * (p:ℝ)^(s-1)) ≤ R) :
    Good (avg p s D R) := by
  refine ⟨avg_const,fun h => avg_mono h,avg_swap,avg_independent,?_,?_,?_⟩
  · intro v hv hv'
    have h := lower_at hp hR hs hRH hround (w:=0) (v:=v) (k:=0.06125) (q:=3)
      (by norm_num) (by norm_num) ((exp_le_exp.mpr (by linarith : -v ≤ 1.09)).trans e109)
      (by linarith) (by have h := b1; norm_num at h ⊢; exact h) (by linarith)
    rw [zero_add] at h
    exact (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le).trans h
  · intro v hv hv'
    have h := lower_at hp hR hs hRH hround (w:=1.09) (v:=v) (k:=0.0205) (q:=1)
      (by norm_num) (by norm_num) (exp_le_one_iff.mpr (by linarith))
      (by linarith) (by have h := b2; norm_num at h ⊢; exact h) hv'
    exact (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le).trans h
  · intro u hu hu'
    let A := D/2 + (-1.09-u)*R
    have huA : s * exp (-A/R) ≤ 0.184*exp u := by
      have hh : log s + (-A/R) ≤ -1.6968+u := by
        unfold A
        rw [← le_sub_iff_add_le',div_le_iff₀ hR]
        linarith only [hRH,mul_le_mul_of_nonneg_left
          (harmonic_refined (by omega : 10000 ≤ s)) hR.le]
      have h := exp_le_exp.mpr hh
      rw [exp_add,exp_log (Nat.cast_pos.mpr (by omega : 0 < s)),exp_add] at h
      exact h.trans (mul_le_mul_of_nonneg_right b3 (exp_pos _).le)
    have ht : tail (s-1) R (-A) ≤ s * exp (-A/R) := by
      generalize h : exp (-A/R) = z
      have hz : 0 ≤ z := h ▸ (exp_pos _).le
      have hh := one_add_mul_le_pow
        (by linarith only [le_max_right (1-z) (0:ℝ)] : -2 ≤ max (1-z) 0-1) (s-1)
      rw [show 1+(max (1-z) 0 - 1) = max (1-z) 0 by ring] at hh
      unfold tail
      rw [h]
      linarith only [hh,mul_le_mul_of_nonneg_left (le_max_left (1-z) (0:ℝ))
        (Nat.cast_nonneg (α:=ℝ) (s-1)),
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le s 1)) hz]
    have hall : avg p s D R (fun x _ => hit (-1.09-u) x) ≤ 0.184 * exp u := by
      refine le_trans ?_ (ht.trans huA)
      conv => rhs; rw [← avg_const (p:=p) (s:=s) (D:=D) (R:=R) (tail (s-1) R (-A))]
      rw [avg_eq,avg_eq]
      apply div_le_div_of_nonneg_right _ total_pos.le
      refine le_trans ?_ (Maximum.maximum (by omega : 0 < p) hR (by omega : 2 ≤ s) A)
      refine sum_le_sum fun x _ => ?_
      unfold hit X
      simp only [le_div_iff₀ hR, le_sub_iff_add_le, add_comm _ ((D:ℝ)/2), A, le_refl]
    change _ ≤ avg p s D R ((fun _ _ => (1:ℝ)) - fun x _ => hit (-1.09-u) x)
    rw [map_sub,avg_const]
    exact sub_le_sub_left hall _

#print axioms good

end OAI.NumberTheory.ABC.Count.Joint
