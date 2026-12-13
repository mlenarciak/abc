module

public import QuadLoss
public import QuadDivisor
import all QuadDivisor
import Mathlib.Tactic.LinearCombination

/-! A single weak block collecting two repeated-prime layers. -/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational Probes Finset

variable {E T J n : ℕ} {τ u : ℝ}

private lemma index_gain (hτ : 0 ≤ τ) (hJ : 3 * (J:ℝ) + 1 ≤ τ * T)
    (hu : 0 ≤ u) (x : Fin E) :
    (T:ℝ) * ((1/(divisor u:ℝ))*((powIdx x:ℝ)-1) +
        ((powIdx x:ℝ)-1-mark x)/16 - u*powIdx x - 2*τ*powIdx x) ≤
       remain (1/8 - 7/(8*divisor u) + 7*u/4) (2*T/7) J x := by
  by_cases hx : 1 < powIdx x
  · have hx' : (2:ℝ) ≤ powIdx x := by exact_mod_cast (show 2 ≤ powIdx x from hx)
    have hq : (1:ℝ)/16 ≤ 1/14 - 1/(divisor u:ℝ)/2 := by
      linarith only [div_bound u]
    have hδ : 0 ≤ 1/8 - 7/(8*divisor u) + 7*u/4 := by
      rw [show 7/(8*divisor u)=7/8*(1/(divisor u:ℝ)) by ring]
      linarith only [hu,div_bound u]
    have h1 : 2*(T:ℝ) ≤ 7*((2*T/7:ℕ):ℝ)+7 := by
      exact_mod_cast (show 2*T ≤ 7*(2*T/7)+7 by omega)
    have h2 : 7*((2*T/7:ℕ):ℝ) ≤ 2*(T:ℝ) := by
      exact_mod_cast Nat.mul_div_le (2*T) 7
    have h3 : 1 ≤ τ*T := by linarith only [hJ,Nat.cast_nonneg (α:=ℝ) J]
    have hg := remain_bound (δ := 1/8-7/(8*divisor u)+7*u/4) (U:=2*T/7) hτ hJ x
    rw [mark,ite_eq_left hx,Nat.cast_one]
    have ht := Nat.cast_nonneg (α:=ℝ) T
    have h₁ := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (powIdx x:ℝ)-1 by linarith only [hx'])
    have h₂ := mul_le_mul_of_nonneg_right h2
      (mul_nonneg hδ (Nat.cast_nonneg (α:=ℝ) (powIdx x)))
    have h₃ := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) (powIdx x))
    have h₄ := mul_le_mul_of_nonneg_right hq
      (mul_nonneg ht (show 0 ≤ (powIdx x:ℝ)-2 by linarith only [hx']))
    simp only [div_eq_mul_inv,mul_inv] at hg h₁ h₂ h₃ h₄ ⊢
    linarith only [hg,h₁,h₂,h₃,h₄,hx']
  · have hx' : powIdx x=1 := Nat.le_antisymm (le_of_not_gt hx) (powIdx_pos x)
    refine le_trans ?_ (Nat.cast_nonneg _)
    rw [mark,ite_eq_right hx,hx',Nat.cast_one,Nat.cast_zero]
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    simp only [sub_self,mul_zero,mul_one]
    linarith only [hu,hτ]

lemma weak_gain (G : Factors E n) (hτ : 0 ≤ τ) (hJ : 3 * (J:ℝ) + 1 ≤ τ * T)
    (hu : 0 ≤ u) (hn : 0 < n) (hE : 1 / (E:ℝ) ≤ τ / 3) :
    T * (loss n/(divisor u) + second n/16 - u*log n - 3*τ*log n) ≤
      log (G.divisor (1/8 - 7/(8*divisor u) + 7*u/4) (2*T/7) J) := by
  have hp := Real.log_nonneg (Nat.one_le_cast (α:=ℝ).mpr hn)
  have he : log n/E ≤ log n*(τ/3) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hE hp
  have h₁ : loss n - τ/3*log n ≤ ∑ x, ((powIdx x:ℝ)-1)*log (G.g x) := by
    simp only [sub_mul,one_mul,sum_sub_distrib,G.sum_log,loss]
    linarith only [he,G.overhead]
  have h₂ : second n - 2*(τ/3)*log n ≤ ∑ x, ((powIdx x:ℝ)-1-mark x)*log (G.g x) := by
    refine le_trans ?_ (second_grouping G hn)
    rw [mul_div_assoc]
    linarith only [he]
  have hd := divisor_pos u
  have hq := mul_le_mul_of_nonneg_right (div_bound u) (mul_nonneg hτ hp)
  have hh := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1/(divisor u:ℝ) by positivity)
  have h₃ : loss n/(divisor u) = (1/(divisor u:ℝ))*loss n := by ring
  calc
    _ ≤ T * ((1/(divisor u:ℝ)) * (∑ x, ((powIdx x:ℝ)-1)*log (G.g x)) +
       (∑ x, ((powIdx x:ℝ)-1-mark x)*log (G.g x))/16 - u*log n - 2*τ*log n) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [h₃]
      linarith only [hh,h₂,hq,mul_nonneg hτ hp]
    _ = ∑ x, ((T:ℝ) * ((1/(divisor u:ℝ))*((powIdx x:ℝ)-1) +
        ((powIdx x:ℝ)-1-mark x)/16 - u*powIdx x - 2*τ*powIdx x)) * log (G.g x) := by
      rw [← G.sum_log,Finset.mul_sum,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,
        ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [Factors.divisor,G.log_prod]
      exact sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right (index_gain hτ hJ hu x) (G.log_nonneg x)

#print axioms weak_gain
end ABCHeight.Quad
