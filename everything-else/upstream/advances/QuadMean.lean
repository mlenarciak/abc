module

public import QuadRates
import all OAI.NumberTheory.ABC.Count.Concentration
import all OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
namespace ABCHeight.Quad

open ABCHeight.Separate

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open Count Count.Tilt Finset Real
open Finsupp (weight)

variable {s p D k : ℕ} {R E m t α θ : ℝ}

private lemma harmonic_upper (h : Params s p D k R E m t α θ) :
    H s ≤ 1 + log m := by
  have hh := harmonic_le_one_add_log s
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  rw [H,sum_slots s (fun j => (j:ℝ)⁻¹),← h.heq]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hh
  intro i hi
  exact mem_Icc.mpr ⟨(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2.le⟩

private lemma shifted (h : Params s p D k R E m t α θ) :
    ∑ j ∈ slots s, (rate θ j.val)⁻¹ ≤ 3*k/4 + H s := by
  rw [sum_slots s (fun j => (rate θ j)⁻¹)]
  rw [show Ioo 0 s = Ico 1 s by ext j; simp; omega]
  have hs : 3 ≤ s := by
    exact_mod_cast (show (3:ℝ) ≤ s by linarith only [h.hm,h.heq])
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 3) hs]
  apply add_le_add
  · have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
    rw [sum_Ico_succ_top (by decide : 1 ≤ 2)]
    rw [sum_Ico_succ_top (by decide : 1 ≤ 1)]
    rw [Ico_self,sum_empty,zero_add]
    have h₁ : rate θ 1=2/(k:ℝ) := by
      rw [rate,ite_eq_right (by decide : (1:ℕ)≠0),max_eq_left,h.hθeq]
      · ring
      · push_cast
        linarith only [h.hθ]
    have h₂ : rate θ 2=4/(k:ℝ) := by
      rw [rate_high h.hθ'.le le_rfl,h.hθeq]
      push_cast
      ring
    rw [h₁,h₂]
    field_simp
    linarith
  · rw [H,sum_slots s (fun j => (j:ℝ)⁻¹)]
    refine sum_le_sum_of_injOn (fun j => j-2) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro i hi j hj he
      simp only [mem_coe,mem_Ico] at hi hj
      dsimp at he
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_Ico.mp hj
      exact mem_Ioo.mpr (by omega)
    · intro i hi
      have ho : 2 < i := (mem_Ico.mp hi).1
      have hp : (0:ℝ) < ↑(i-2:ℕ) := Nat.cast_pos.mpr (by omega)
      exact inv_anti₀ hp (by
        rw [Nat.cast_sub ho.le,rate_high h.hθ'.le ho.le]
        push_cast
        linarith only [h.hθ'])

@[expose] public def side (p : ℕ) (j : Fin 2) (i : Slot s) :=
  if i.1=j then wt p i else 0

private lemma center_upper (hp : 0 < p) (h : Params s p D k R E m t α θ) (j : Fin 2)
    (a : Slot s → ℝ) (ha : ∀ i, energy' p θ i ≤ a i) :
    center (both s) a (side p j) R ≤ 3*(D:ℝ)/10 := by
  have heq : center (both s) a (side p j) R =
      ∑ i ∈ slots s, μ R (a (j,i))*(p:ℝ)^i.val := by
    rw [center,both,sum_product,sum_eq_single j]
    · simp [side,wt]
    · intro i _ hi
      simp [side,hi]
    · simp
  rw [heq]
  refine le_trans (b := R * ∑ j ∈ slots s, (rate θ j.val)⁻¹) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hw : 0 < (p:ℝ)^i.val := by positivity
    have hr : 0 < rate θ i.val := rate_pos h.hθ' (mem_filter.mp hi).2
    have h₀ : rate θ i.val * (p:ℝ)^i.val ≤ a (j,i) := ha (j,i)
    calc
      _ ≤ R / a (j,i) * (p:ℝ)^i.val :=
        mul_le_mul_of_nonneg_right (μ_le h.hR ((mul_pos hr hw).trans_le h₀)) hw.le
      _ ≤ R / (rate θ i.val * (p:ℝ)^i.val) * (p:ℝ)^i.val :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.hR.le (mul_pos hr hw) h₀) hw.le
      _ = _ := by rw [← div_div, div_mul_cancel₀ _ hw.ne', div_eq_mul_inv]
  · linarith only [h.hsmall,h.hRD,h.scale,h.hR,
      mul_le_mul_of_nonneg_left (harmonic_upper h) h.hR.le,
      mul_le_mul_of_nonneg_left (shifted h) h.hR.le]

private lemma sum_inv_sq (s : ℕ) :
    ∑ i ∈ Ico 1 s, (i:ℝ)⁻¹^2 ≤ 2 := by

  have aux (n : ℕ) (hn : 0 < n) :
      ∑ i ∈ Ico 1 (n+1), (i:ℝ)⁻¹^2 ≤ 2-(n:ℝ)⁻¹ := by
    induction n with
    | zero => omega
    | succ k hk =>
      by_cases hk' : k=0
      · subst k; norm_num [show Ico 1 (1+1) = {1} by decide]
      have hv : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk')
      specialize hk (Nat.pos_of_ne_zero hk')
      rw [sum_Ico_succ_top (by omega : 1 ≤ k+1),Nat.cast_succ]
      refine (add_le_add_left hk _).trans ?_
      field_simp
      linarith
  by_cases hs : s=0
  · subst s;norm_num
  refine le_trans ?_ ((aux s (Nat.pos_of_ne_zero hs)).trans (sub_le_self _ (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (Nat.le_succ s))
    (fun _ _ _ => by positivity)

private lemma shifted_sq (h : Params s p D k R E m t α θ) :
    ∑ j ∈ slots s, (rate θ j.val)⁻¹^2 ≤ 5*(k:ℝ)^2/16 + 2 := by
  rw [sum_slots s (fun j => (rate θ j)⁻¹^2)]
  rw [show Ioo 0 s = Ico 1 s by ext j; simp; omega]
  have hs : 3 ≤ s := by
    exact_mod_cast (show (3:ℝ) ≤ s by linarith only [h.hm,h.heq])
  rw [← sum_Ico_consecutive _ (by decide : 1 ≤ 3) hs]
  apply add_le_add
  · have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr h.kpos
    rw [sum_Ico_succ_top (by decide : 1 ≤ 2)]
    rw [sum_Ico_succ_top (by decide : 1 ≤ 1)]
    rw [Ico_self,sum_empty,zero_add]
    have h₁ : rate θ 1=2/(k:ℝ) := by
      rw [rate,ite_eq_right (by decide : (1:ℕ)≠0),max_eq_left,h.hθeq]
      · ring
      · push_cast
        linarith only [h.hθ]
    have h₂ : rate θ 2=4/(k:ℝ) := by
      rw [rate_high h.hθ'.le le_rfl,h.hθeq]
      push_cast
      ring
    rw [h₁,h₂]
    field_simp
    linarith
  · refine le_trans ?_ (sum_inv_sq s)
    refine sum_le_sum_of_injOn (fun j => j-2) ?_ ?_ ?_ (fun _ _ _ => by positivity)
    · intro i hi j hj he
      simp only [mem_coe,mem_Ico] at hi hj
      dsimp at he
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have := mem_Ico.mp hj
      exact mem_Ico.mpr (by omega)
    · intro i hi
      have ho : 2 < i := (mem_Ico.mp hi).1
      have hp : (0:ℝ) < ↑(i-2:ℕ) := Nat.cast_pos.mpr (by omega)
      apply pow_le_pow_left₀ (inv_nonneg.mpr (rate_pos h.hθ' (by omega : 0 < i)).le)
      exact inv_anti₀ hp (by
        rw [Nat.cast_sub ho.le,rate_high h.hθ'.le ho.le]
        push_cast
        linarith only [h.hθ'])

private lemma mu_var_sharp {z : ℝ} (hR : 0 < R) (hz : 0 < z) :
    μ R z * (μ R z+1) ≤ (R/z)^2 := by
  have hh : z/R/2 ≤ Real.sinh (z/R/2) := self_le_sinh_iff.mpr (by positivity)
  rw [Real.sinh_eq] at hh
  have hl := mul_le_mul_of_nonneg_right hh (exp_pos (z/R/2)).le
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,sub_mul,←exp_add,←exp_add,
    add_halves,neg_add_cancel,exp_zero] at hl
  have hw : μ R z * exp (z/R/2) ≤ R/z := by
    rw [μ,inv_mul_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity)))]
    field_simp at hl ⊢
    linarith only [hl]
  rw [one_add hR hz]
  convert pow_le_pow_left₀ (mul_nonneg (μ_pos hR hz).le (exp_pos _).le) hw 2 using 1
  rw [sq,mul_mul_mul_comm,← exp_add,add_halves,mul_assoc]

private lemma proxy (hp : 0 < p) (h : Params s p D k R E m t α θ) (j : Fin 2) :
    varianceProxy (both s) (energy' p θ) (side p j) R ≤ 3*(D:ℝ)^2/320 := by
  rw [varianceProxy,both,sum_product,sum_eq_single j]
  · refine le_trans (b := R^2*∑ i ∈ slots s, (rate θ i.val)⁻¹^2) ?_ ?_
    · rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hw : 0 < (p:ℝ)^i.val := by positivity
      have hr : 0 < rate θ i.val := rate_pos h.hθ' (mem_filter.mp hi).2
      have hx : 0 < energy' p θ (j,i) := mul_pos hr hw
      refine (mul_le_mul_of_nonneg_right (mu_var_sharp h.hR hx) (sq_nonneg _)).trans ?_
      simp only [side,ite_true,wt,energy']
      field_simp
      linarith
    · have hR := h.hR
      have h₁ := pow_le_pow_left₀ (by positivity) h.hsmall 2
      have h₂ := pow_le_pow_left₀ hR.le h.hRD 2
      linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (shifted_sq h) (sq_nonneg R),
        sq_nonneg (D:ℝ)]
  · intro i _ hi
    simp [side,hi]
  · simp

/-- Summation by parts allows an arbitrary nonnegative test on the other side. -/
private lemma tilted (hp : 0 < p) (h : Params s p D k R E m t α θ) (j : Fin 2)
    (a : Slot s → ℝ) (ha : ∀ i, energy' p θ i ≤ a i)
    (g : Exps s → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hg' : ∀ i : Slot s, i.1=j → ∀ x, g (x+Finsupp.single i 1)=g x) :
    ∑ x ∈ Iic (box s D), mass a R x * ((weight (side p j) x - 3*D/10) * g x) ≤ 0 := by
  refine le_trans (b:=∑ x ∈ Iic (box s D), mass a R x *
      ((weight (side p j) x - center (both s) a (side p j) R)*g x)) ?_ ?_
  · exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (center_upper hp h j a ha) _) (hg x))
      (exp_pos _).le
  let J (x : Exps s) (i : Slot s) := mass a R x * (((x i:ℝ)-μ R (a i))*g x)
  suffices ∑ x ∈ Iic (box s D), ∑ i ∈ both s, side p j i * J x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans support_box
    have hxw : weight (side p j) x = ∑ i ∈ both s, (x i:ℝ)*side p j i := by
      simp [Finsupp.weight_apply,Finsupp.sum_of_support_subset _ hxt]
    unfold center J
    rw [hxw,← sum_sub_distrib,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  by_cases hu : i.1=j
  · rw [← mul_sum,side,ite_eq_left hu]
    refine mul_nonpos_of_nonneg_of_nonpos (Witt.wt_nonneg p i) ?_
    have he : 0 < a i := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3)
      ((h.hlo i (mem_both.mp hi)).trans (ha i))
    simpa [J] using stein_at (N:=box s D) h.hR he g (le_refl 0)
      (by simp [hg' i hu]) (fun x _ => hg x)
  · simp [side,hu]

public lemma after_mean (hp : 0 < p) (h : Params s p D k R E m t α θ) :
    ∑ x ∈ Iic (box s D), mass (after p θ) R x * weight (xWt p) x ≤
      (∑ x ∈ Iic (box s D), mass (after p θ) R x) * D := by
  have hu := tilted hp h 0 (after p θ) (grade_ge (n:=1) (by linarith only [h.hθ]) p)
    (fun _ => 1) (by simp) (by simp)
  rw [sum_mul,← sub_nonpos,← sum_sub_distrib]
  refine le_trans ?_ hu
  refine sum_le_sum fun x _ => ?_
  rw [mul_one,←mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by linarith only [(Nat.cast_nonneg D : (0:ℝ) ≤ D)]) _) (exp_pos _).le

#print axioms proxy
end ABCHeight.Quad
