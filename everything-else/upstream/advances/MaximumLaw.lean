module
public import GeometricBox
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Maximum

open OAI.NumberTheory.ABC.Witt Sharp Tilt Finset Real
open Finsupp (weight)

variable {s p D : ℕ} {R : ℝ}

/-- The survival envelope of the maximum of j rate-one exponentials. -/
@[expose] public def tail (j : ℕ) (R u : ℝ) :=
  1 - max (1 - exp (u/R)) 0 ^ j

lemma tail_mono (hR : 0 < R) (j : ℕ) : Monotone (tail j R) := by
  intro u v huv
  exact sub_le_sub_left (pow_le_pow_left₀ (le_max_right ..)
    (max_le_max (sub_le_sub_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right huv hR.le)) _) le_rfl) j) _

/-- Jensen on two points encodes the spacing recursion. -/
lemma spacing (j : ℕ) (z q : ℝ) (hz : 0 ≤ z) (hq : 0 < q) (hq' : q ≤ 1) :
    max (1-z) 0 ^ (j+1) ≤ (1-q^(j+1)) * max (1-z) 0 ^ j +
      q^(j+1) * max (1-z/q) 0 ^ (j+1) := by
  by_cases hu : 1 ≤ z
  · have hh : max (1-z) 0 = 0 := max_eq_right (by linarith)
    rw [hh, zero_pow (Nat.succ_ne_zero _)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq.le hq')) (by positivity)) (by positivity)
  have hp : 0 < 1-z := by linarith
  let v := max (q-z) 0
  have hv : 0 ≤ v := le_max_right ..
  have hh : q ≤ z*1 + (1-z)*(v/(1-z)) := by
    rw [mul_div_cancel₀ _ hp.ne',mul_one]
    linarith only [show q-z ≤ v from le_max_left ..]
  have hc := (convexOn_pow (𝕜 := ℝ) (j+1)).2 (x:=1) (y:=v/(1-z))
    (show (0:ℝ) ≤ 1 by norm_num) (show 0 ≤ v/(1-z) by positivity)
    hz hp.le (by ring)
  simp only [smul_eq_mul,one_pow,mul_one] at hc
  rw [mul_one] at hh
  have h := (pow_le_pow_left₀ hq.le hh (j+1)).trans hc
  have hk := mul_le_mul_of_nonneg_right h (pow_nonneg hp.le j)
  have he : (1-z)*(v/(1-z))^(j+1)*(1-z)^j = v^(j+1) := by
    rw [div_pow,pow_succ (1-z)]
    field_simp
  rw [add_mul,he] at hk
  have hv' : q*max (1-z/q) 0 = v := by
    rw [mul_max_of_nonneg _ _ hq.le,mul_zero,mul_sub,mul_one,mul_div_cancel₀ _ hq.ne']
  rw [max_eq_left hp.le,← mul_pow,hv',pow_succ (1-z)]
  linarith only [hk]

lemma step (hR : 0 < R) (j : ℕ) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    (1-exp (-(((j:ℝ)+1)*d/R))) * tail j R u +
     exp (-(((j:ℝ)+1)*d/R)) * tail (j+1) R (u+d) ≤ tail (j+1) R u := by
  let q := exp (-(d/R))
  have hq : 0 < q := exp_pos _
  have hq' : q ≤ 1 := exp_le_one_iff.mpr (by simp; positivity)
  have he : exp (-(((j:ℝ)+1)*d/R)) = q^(j+1) := by
    unfold q
    rw [← exp_nat_mul,Nat.cast_succ]; congr 1;ring
  have he' : exp ((u+d)/R) = exp (u/R)/q := by
    unfold q
    rw [exp_neg,div_inv_eq_mul,← exp_add,add_div]
  unfold tail
  rw [he,he']
  linarith only [spacing j (exp (u/R)) q (exp_pos _).le hq hq']

lemma first (hR : 0 < R) {d : ℝ} (hd : 0 ≤ d) (u : ℝ) :
    (1-exp (-(d/R))) * (if 0 ≤ u then 1 else 0) +
      exp (-(d/R)) * tail 1 R (u+d) ≤ tail 1 R u := by
  by_cases hu : 0 ≤ u
  · have hh (t : ℝ) (ht : 0 ≤ t) : tail 1 R t = 1 := by
      have h := Real.one_le_exp (div_nonneg ht hR.le)
      rw [tail,max_eq_right (sub_nonpos.mpr h),pow_one,sub_zero]
    rw [hh _ hu,hh _ (add_nonneg hu hd),ite_eq_left hu];ring_nf; exact le_rfl
  simpa only [ite_eq_right hu,Nat.cast_zero,zero_add,one_mul,show tail 0 R u=0 by simp [tail]]
    using step hR 0 hd u

/-- On any cutoff box the weighted upper tail is dominated by that of
a maximum of s−1 rate-one exponentials, with no error term. -/
public theorem maximum (hp : 0 < p) (hR : 0 < R) (hs : 2 ≤ s) (A : ℝ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x * (if A ≤ weight (xWt p) x then 1 else 0) ≤
      ∑ x ∈ Iic (box s D), mass (energy p) R x * tail (s-1) R (-A) := by
  let Z := Iic (box s D)
  let μx : Exps s → ℝ := mass (energy p) R
  have h (j : ℕ) (hj : 1 ≤ j) (hjs : j < s) :
      ∑ x ∈ Z, μx x * (if A ≤ weight (xWt p) x then 1 else 0) ≤
        ∑ x ∈ Z, μx x * tail j R (remainder p j x - A) := by
    induction j, hj using Nat.le_induction with
    | base =>
      let i : Slot s := (0, ⟨1,hjs⟩)
      have hd : 0 < (p:ℝ)^(0+1) := by positivity
      have he : energy p i = (p:ℝ)^(0+1) := by simp [energy, wt, i]
      have hpeel := peel (N:=box s D) i hR hd.le (show 0 < energy p i by rwa [he])
        (fun x => remainder p 1 x - A) (fun x => by rw [rem_fixed hjs])
        (fun u => if 0 ≤ u then 1 else 0) (tail 1 R) (tail_mono hR _)
        (fun u => by rw [he]; exact first hR hd.le u)
      refine le_trans ?_ hpeel
      refine sum_le_sum fun x hx => ?_
      rw [← rem_zero x hx, rem_split (j:=0) hjs]
      simp only [i, μx, ← add_sub_right_comm, sub_nonneg]
      exact le_rfl
    | succ j hj ih =>
      let i : Slot s := (0, ⟨j+1,hjs⟩)
      have hd : 0 < (p:ℝ)^(j+1) := by positivity
      have he : energy p i = ((j:ℝ)+1) * (p:ℝ)^(j+1) := by simp [energy, wt, i]
      have hpeel := peel (N:=box s D) i hR hd.le (show 0 < energy p i by rw [he]; positivity)
        (fun x => remainder p (j+1) x - A) (fun x => by rw [rem_fixed hjs])
        (tail j R) (tail (j+1) R) (tail_mono hR _)
        (fun u => by rw [he]; exact step hR j hd.le u)
      refine (ih (by omega)).trans (le_trans ?_ hpeel)
      refine sum_le_sum fun x _ => ?_
      rw [rem_split hjs, add_sub_right_comm]
  refine (h (s-1) (by omega) (by omega)).trans ?_
  refine sum_le_sum fun x _ => ?_
  rw [rem_end hs, zero_sub]

#print axioms maximum
end OAI.NumberTheory.ABC.Count.Maximum
