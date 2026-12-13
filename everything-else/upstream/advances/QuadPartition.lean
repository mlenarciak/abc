module

public import QuadRates
import all GeometricBox
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-! Exact partition-function comparison between the input and post-power filtrations. -/
noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Count.Sharp Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

private lemma wt_after (x : Exps s) :
    weight (after p θ) x = weight (energy' p θ) x + θ * remainder p 1 x := by
  let v : Slot s → ℝ := fun i => if i.1=0 ∧ 2 ≤ i.2.val then wt p i else 0
  have he : after p θ = (energy' p θ + θ • v : Slot s → ℝ) := rfl
  rw [he,weight_add,weight_smul]
  congr 2
  rw [Finsupp.weight_apply,Finsupp.sum_of_support_subset _ (subset_univ _)]
  · simp [v, Fintype.sum_prod_type, Fin.sum_univ_two, wt,remainder,sum_filter,Nat.lt_iff_add_one_le]
  · simp

private def run (p s D : ℕ) (R θ : ℝ) (j : ℕ) :=
  ∑ x ∈ Iic (box s D), mass (energy' p θ) R x * exp (-(θ*remainder p j x / R))

private lemma run_nonneg (j : ℕ) : 0 ≤ run p s D R θ j :=
  sum_nonneg fun _ _ => by unfold mass; positivity

private lemma ratio_step (hp : 0 < p) (h : Params s p D k R E m t α θ)
    {j : ℕ} (hj : 0 < j) (hs : j+1 < s) :
    ((j:ℝ)+4/k)*run p s D R θ j ≤
    ((j:ℝ)-1+4/k) * exp (2/k*(j:ℝ)⁻¹ + 1/(4*s)) * run p s D R θ (j+1) := by
  let i : Slot s := (0,⟨j+1,hs⟩)
  let z := j-1+4/(k:ℝ)
  have hz : rate θ (j+1) = z := by
    rw [rate_high h.hθ'.le (by omega),h.hθeq]
    unfold z
    push_cast
    ring
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hp' : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
  have he : energy' p θ i = z * (p:ℝ)^(j+1) := by rw [← hz]; rfl
  have hθ : 0 < θ := by linarith only [h.hθ]
  have hsm : (z+θ)*(p:ℝ)^(j+1)/R ≤ 1/(8*s) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ h.hR.le) h.hmesh
    have hu : z ≤ (j:ℝ)+1 := by rw [← hz]; simpa using rate_le hθ.le (j+1)
    have hv : (j:ℝ)+1+1 ≤ s := by exact_mod_cast hs
    exact mul_le_mul (by linarith only [hu,hv,h.hθ',hk])
      (pow_le_pow_right₀ hp' (by omega)) (by positivity) (by positivity)
  have hN : ((box s D) i : ℝ) = s * (D:ℝ) := by simp [i,box_apply]
  have hs' : 0 < (s:ℝ) := by rw [h.heq]; exact h.mpos
  have hD : 0 < (D:ℝ) := by linarith only [h.hRD,h.hR]
  have hpeel := peel_neg i hθ hs' hD (show 0 < z by rw [← hz]; exact rate_pos h.hθ' (by omega))
    (by rw [← he]; exact (by norm_num : (1:ℝ) ≤ 3).trans (h.hlo i (Nat.succ_pos j)))
    (one_le_pow₀ hp') h.hR h.RD hsm he hN (remainder p (j+1)) (rem_fixed hs)
  have hpp : (z+θ)*run p s D R θ j ≤ z*exp (1/(4*s))*run p s D R θ (j+1) := by
    simpa only [run,rem_split hs] using hpeel
  let β := 2/(k:ℝ)*(j:ℝ)⁻¹
  have hh : (j:ℝ)+4/k ≤ exp β * (z+θ) := by
    have h₀ : 0 ≤ β := by unfold β; positivity
    have h₁ : β*j = 2/k := by unfold β; field_simp
    have heq : 4/(k:ℝ)=2*(2/k) := by ring
    have h₂ : (j:ℝ) ≤ z+θ := by
      unfold z
      rw [h.hθeq]
      linarith only [heq,show 0 < 2/(k:ℝ) by positivity]
    have h₃ := mul_le_mul_of_nonneg_right (add_one_le_exp β) (hj'.le.trans h₂)
    have h₄ := mul_le_mul_of_nonneg_left h₂ h₀
    rw [show z+θ = (j:ℝ)+2/k by unfold z;rw [h.hθeq];ring] at h₃ h₄ ⊢
    linarith only [h₁,h₃,h₄,heq]
  refine (mul_le_mul_of_nonneg_right hh (run_nonneg _)).trans ?_
  rw [mul_assoc,exp_add]
  exact (mul_le_mul_of_nonneg_left hpp (exp_pos _).le).trans_eq (by unfold z β; ring)

private def charge (k s j : ℕ) :=
  2/(k:ℝ) * (∑ i ∈ Ico 1 j, (i:ℝ)⁻¹) + (j-1:ℝ)/(4*s)

private lemma load_le (h : Params s p D k R E m t α θ) :
    charge k s (s-1) ≤ 7/3 := by
  have hh := harmonic_le_one_add_log s
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hs : 0 < (s:ℝ) := by rw [h.heq]; exact h.mpos
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  unfold charge
  have h₁ : ∑ i ∈ Ico 1 (s-1), (i:ℝ)⁻¹ ≤ 1 + log s := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hh
    intro i hi
    have := mem_Ico.mp hi
    exact mem_Icc.mpr (by omega)
  have h₂ : 2/(k:ℝ) * (1+log s) ≤ 25/12 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hk,h.heq]
    linarith only [h.hk,h.hklog]
  have h₃ : (((s-1:ℕ):ℝ)-1)/(4*s) ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hs,(Nat.cast_le.mpr (Nat.sub_le s 1) : ((s-1:ℕ):ℝ) ≤ s)]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2/(k:ℝ))]

private lemma partition_recur (hp : 0 < p) (h : Params s p D k R E m t α θ)
    (j : ℕ) (hj : 0 < j) (hs : j < s) :
    ((j:ℝ)-1+4/k) * run p s D R θ 1 ≤
    4/k * exp (charge k s j) * run p s D R θ j := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j=0
    · simp [hz,charge]
    have hj₀ := Nat.pos_of_ne_zero hz
    have hi := ih hj₀ (by omega)
    have hstep := ratio_step hp h hj₀ hs
    have hθ : 0 < (j:ℝ)-1+4/k := by
      have hh : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr hj₀
      linarith only [hh,show 0 < 4/(k:ℝ) by positivity]
    have he : charge k s (j+1) = charge k s j + (2/k*(j:ℝ)⁻¹+1/(4*s)) := by
      unfold charge
      rw [sum_Ico_succ_top hj₀]
      push_cast
      ring
    rw [he,exp_add,Nat.cast_succ,add_sub_cancel_right]
    apply le_of_mul_le_mul_left _ hθ
    linear_combination ((j:ℝ)+4/k)*hi + (4/k*exp (charge k s j))*hstep

public theorem partition_bound (hp : 0 < p) (h : Params s p D k R E m t α θ) :
    ((s:ℝ)*k) * (∑ x ∈ Iic (box s D), mass (after p θ) R x) ≤
      44 * (∑ x ∈ Iic (box s D), mass (energy' p θ) R x) := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
  have hs : 2 ≤ s := h.hs
  have he : run p s D R θ 1 = ∑ x ∈ Iic (box s D), mass (after p θ) R x := by
    refine sum_congr rfl fun x _ => ?_
    rw [mass,mass,wt_after,add_div,neg_add,exp_add]
  have hend : run p s D R θ (s-1) = ∑ x ∈ Iic (box s D), mass (energy' p θ) R x := by
    simp [run,rem_end hs]
  rw [← he,← hend]
  have hi := partition_recur hp h (s-1) (by omega) (by omega)
  have ht : (s:ℝ)*21/22 ≤ ((s-1:ℕ):ℝ)-1+4/k := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith only [h.hm,h.heq,show 0 < 4/(k:ℝ) by positivity]

  have hd : exp (charge k s (s-1)) ≤ 21/2 := by
    refine (exp_le_exp.mpr (load_le h)).trans ?_
    rw [← le_log_iff_exp_le (by norm_num : (0:ℝ) < 21/2)]
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/7)
    rw [show (6:ℝ)/7=(7/6:ℝ)⁻¹ by norm_num,log_inv] at hh
    rw [show (21:ℝ)/2=3^2*(7/6) by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    push_cast
    linarith only [log_three_gt_d9,hh]
  have hh := (mul_le_mul_of_nonneg_right ht (run_nonneg _)).trans hi
  have hq := mul_le_mul_of_nonneg_left hh hk.le
  rw [← mul_assoc,← mul_assoc,← mul_assoc (k:ℝ) (4/k),mul_div_cancel₀ _ hk.ne'] at hq
  have hv : 0 ≤ run p s D R θ (s-1) := run_nonneg _
  linarith only [hq,mul_le_mul_of_nonneg_right hd hv,hv]

#print axioms partition_bound
end ABCHeight.Quad
