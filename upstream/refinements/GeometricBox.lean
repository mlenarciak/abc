module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The recursive stop-loss comparison is local. It uses only the finite
   summation by parts identity in Count.Tilt. -/

public import OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Sharp

open OAI.NumberTheory.ABC.Witt Tilt Finset Real
open Finsupp (weight single)

section
variable {σ : Type*} [DecidableEq σ] {N : σ →₀ ℕ} {a : σ → ℝ} {R d : ℝ}

/-- Eliminate one coordinate using a supersolution of the geometric recursion.
The comparison works on any finite box, with no truncation error. -/
lemma peel (i : σ) (hR : 0 < R) (hd : 0 ≤ d) (he : 0 < a i)
    (y : (σ →₀ ℕ) → ℝ) (hy : ∀ x, y (x + single i 1) = y x)
    (f F : ℝ → ℝ) (hF : Monotone F)
    (h : ∀ u, (1 - exp (-(a i / R))) * f u +
        exp (-(a i / R)) * F (u+d) ≤ F u) :
    ∑ x ∈ Iic N, mass a R x * f (y x + x i * d) ≤ ∑ x ∈ Iic N, mass a R x * F (y x) := by
  let q := exp (-(a i / R))
  have hq : 0 < 1 - q := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos he hR)))
  let g (x : σ →₀ ℕ) := mass a R x * (F (y x + x i * d) - F (y x))
  have hg := flux (N:=N) i g (fun x hx => by simp [g, hx])
    (fun x _ => mul_nonneg (exp_pos _).le (sub_nonneg.mpr (hF (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) hd)))))
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hq
  rw [← sum_sub_distrib, mul_sum]
  refine le_trans (b := ∑ x ∈ Iic N, (g x - g (x + single i 1))) ?_
    (by rw [sum_sub_distrib]; exact sub_nonpos.mpr hg)
  refine sum_le_sum fun x _ => ?_
  have step : mass a R (x + single i 1) = mass a R x * q := by
    simp [q, mass, Finsupp.weight_single, ← exp_add, add_div, add_comm]
  unfold g
  rw [step, hy, Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, ← add_assoc]
  unfold q
  have hx : 0 < mass a R x := exp_pos _
  linear_combination mass a R x * h (y x + x i * d)

def initialCap (R u : ℝ) := max u 0 + R * exp (min u 0 / R)

lemma cap_le (hR : 0 < R) (u : ℝ) : initialCap R u ≤ R * exp (u/R) := by
  unfold initialCap
  rcases le_total u 0 with hu|hu
  · rw [max_eq_right hu, min_eq_left hu, zero_add]
  rw [max_eq_left hu, min_eq_right hu, zero_div, exp_zero]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (u/R)) hR.le
  rwa [mul_add, mul_div_cancel₀ _ hR.ne'] at h

lemma cap_mono (hR : 0 < R) : Monotone (initialCap R) := by
  intro u v huv
  exact add_le_add (max_le_max huv le_rfl) (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_min huv le_rfl) hR.le)) hR.le)

lemma cap_step (hR : 0 < R) (hd : 0 ≤ d) (u : ℝ) :
    (1-exp (-(d/R))) * max u 0 + exp (-(d/R)) * initialCap R (u+d) ≤
      initialCap R u := by
  rcases le_total u 0 with hu|hu
  · have hl := mul_le_mul_of_nonneg_left (cap_le hR (u+d)) (exp_pos (-(d/R))).le
    rw [mul_left_comm _ R, ← exp_add, add_div, add_comm (u/R), ← add_assoc, neg_add_cancel, zero_add] at hl
    simpa [initialCap, max_eq_right hu, min_eq_left hu] using hl
  have hud := add_nonneg hu hd
  simp only [initialCap, max_eq_left hu, max_eq_left hud, min_eq_right hu, min_eq_right hud,
    zero_div, exp_zero, mul_one]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (d/R)) hR.le
  rw [mul_add, mul_div_cancel₀ _ hR.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h (exp_pos (-(d/R))).le
  rw [mul_left_comm _ R, ← exp_add, neg_add_cancel, exp_zero] at hh
  linarith only [hh]

lemma exp_step (hR : 0 < R) (j : ℝ) (hj : 0 ≤ j) (d u : ℝ) :
    (1-exp (-((j+1)*d/R))) * (j*R*exp (u/R)) +
     exp (-((j+1)*d/R)) * ((j+1)*R*exp ((u+d)/R)) ≤
       (j+1)*R*exp (u/R) := by
  have h : j+1 - j * exp (-(d/R)) ≤ exp (j*d/R) := by
    rw [mul_div_assoc]
    linarith only [add_one_le_exp (j*(d/R)), mul_le_mul_of_nonneg_left
      (add_one_le_exp (-(d/R))) hj]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ R * exp (u/R) * exp (-(j*d/R)) by positivity)
  rw [mul_assoc _ (exp (-(j*d/R))) (exp (j*d/R)), ← exp_add, neg_add_cancel, exp_zero,
    mul_one] at h'
  rw [show -((j+1)*d/R) = -(j*d/R) + -(d/R) by ring, exp_add,
      add_div, exp_add]
  have hh : exp (-(d/R)) * exp (d/R) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination h' + (exp (-(j*d/R)) * ((j+1)*R*exp (u/R))) * hh

end


variable {s p D : ℕ} {R : ℝ}

def remainder (p j : ℕ) (x : Exps s) : ℝ :=
  ∑ i : Fin s with j < i.val, (x (0,i) : ℝ) * (p:ℝ)^i.val

lemma rem_zero (x : Exps s) (hx : x ∈ Iic (box s D)) :
    remainder p 0 x = weight (xWt p) x := by
  have ht := (Finsupp.support_mono (mem_Iic.mp hx)).trans support_box
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ ht]
  · simp [both, sum_product, xWt, wt, slots, remainder]
  · simp

lemma rem_end (hs : 2 ≤ s) (x : Exps s) : remainder p (s-1) x = 0 := by
  unfold remainder
  exact sum_eq_zero fun i hi => by have := (mem_filter.mp hi).2; omega

lemma rem_split {j : ℕ} (hj : j+1 < s) (x : Exps s) :
    remainder p j x = remainder p (j+1) x + x (0,⟨j+1,hj⟩) * (p : ℝ)^(j+1) := by
  let i : Fin s := ⟨j+1,hj⟩
  let t (j : ℕ) := univ.filter (fun k : Fin s => j < k.val)
  have he : (t j).erase i = t (j+1) := by
    ext k
    simp [t, i, Ne, Fin.ext_iff]
    omega
  have hi : i ∈ t j := mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_self _⟩
  have h := sum_erase_add _ (fun k : Fin s => (x (0,k) : ℝ) * (p:ℝ)^k.val) hi
  rw [he] at h
  exact h.symm

lemma rem_fixed {j : ℕ} (hj : j < s) (x : Exps s) :
    remainder p j (x + single (0,⟨j,hj⟩) 1) = remainder p j x := by
  refine sum_congr rfl fun i hi => ?_
  have hne : (⟨j,hj⟩ : Fin s) ≠ i := fun e => (ne_of_lt (mem_filter.mp hi).2)
    (congrArg Fin.val e)
  simp [hne]

/-- At scale R, the expected stop loss above the threshold A is at most
(s−1)R exp(−A/R). The proof removes the geometric coordinates in order. -/
public theorem calls (hp : 0 < p) (hR : 0 < R) (hs : 2 ≤ s) (A : ℝ) :
    ∑ x ∈ Iic (box s D), mass (energy p) R x * max (weight (xWt p) x - A) 0 ≤
      ∑ x ∈ Iic (box s D), mass (energy p) R x * ((s:ℝ) * R * exp (-A/R)) := by
  let Z := Iic (box s D)
  let μx : Exps s → ℝ := mass (energy p) R
  have hμ : ∀ x : Exps s, 0 ≤ μx x := fun _ => (exp_pos _).le
  have h (j : ℕ) (hj : 1 ≤ j) (hjs : j < s) :
      ∑ x ∈ Z, μx x * max (weight (xWt p) x - A) 0 ≤
        ∑ x ∈ Z, μx x * ((j:ℝ) * R * exp ((remainder p j x - A)/R)) := by
    induction j, hj using Nat.le_induction with
    | base =>
      let i : Slot s := (0, ⟨1,hjs⟩)
      have hd : 0 < (p:ℝ)^(0+1) := by positivity
      have he : energy p i = (p:ℝ)^(0+1) := by simp [energy, wt, i]
      have hpeel := peel (N:=box s D) i hR hd.le (show 0 < energy p i by rwa [he])
        (fun x => remainder p 1 x - A) (fun x => by rw [rem_fixed hjs])
        (fun u => max u 0) (initialCap R) (cap_mono hR)
        (fun u => by rw [he]; exact cap_step hR hd.le u)
      refine le_trans ?_ (hpeel.trans ?_)
      · refine sum_le_sum fun x hx => ?_
        rw [← rem_zero x hx, rem_split (j:=0) hjs]
        simp only [i, μx, add_sub_right_comm]
        exact le_rfl
      · refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)
        rw [Nat.cast_one, one_mul]
        exact cap_le hR _
    | succ j hj ih =>
      let i : Slot s := (0, ⟨j+1,hjs⟩)
      have hd : 0 < (p:ℝ)^(j+1) := by positivity
      have he : energy p i = ((j:ℝ)+1) * (p:ℝ)^(j+1) := by simp [energy, wt, i]
      let F (k u : ℝ) := k * R * exp (u/R)
      have hF : Monotone (F (j+1)) := fun u v huv => mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (div_le_div_of_nonneg_right huv hR.le)) (by positivity)
      have hpeel := peel (N:=box s D) i hR hd.le (show 0 < energy p i by rw [he]; positivity)
        (fun x => remainder p (j+1) x - A) (fun x => by rw [rem_fixed hjs])
        (F j) (F (j+1)) hF
        (fun u => by rw [he]; exact exp_step hR _ (Nat.cast_nonneg _) _ _)
      rw [Nat.cast_succ]
      refine (ih (by omega)).trans (le_trans ?_ hpeel)
      refine sum_le_sum fun x _ => ?_
      rw [rem_split hjs, add_sub_right_comm]
  refine (h (s-1) (by omega) (by omega)).trans ?_
  refine sum_le_sum fun x _ => ?_
  rw [rem_end hs, zero_sub]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hR.le)
    (exp_pos _).le) (hμ x)

end OAI.NumberTheory.ABC.Count.Sharp
