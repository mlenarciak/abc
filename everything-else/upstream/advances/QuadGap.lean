module

public import QuadEndpoint
import Mathlib.Tactic.LinearCombination
import all OAI.NumberTheory.ABC.Rational.ProbesMain

/-! Two independent admissible weights on repeated-prime layers. -/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

open OAI.NumberTheory OAI.NumberTheory.ABC
open Real ABC.Rational Probes

/-- A single bound on the gap and the repeated-prime mass in the gap.
The two inputs b,c may have moving prime support and unrelated exponents. -/
theorem gap {b c m : ℕ} (hb : 0 < b) (hbc : b < c)
    (hc : Nat.Coprime b c) (hm : 10^16 ≤ m) (hH : cutoff m ≤ log c) :
    recovery (1/(m:ℝ))/2*(log c-log (c-b:ℕ)) + loss (c-b)/(13*ratio (order m)) +
      second (c-b)/32 <
      1/2*log (radical (b*c)) + (1201/100)*log c/(m:ℝ) := by
  let a := c-b
  have ha : 0 < a := Nat.sub_pos_of_lt hbc
  have hsum : a+b=c := Nat.sub_add_cancel hbc.le
  have hcop : Nat.Coprime b a := by
    apply Nat.coprime_self_add_right.mp
    rwa [Nat.add_comm,hsum]
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 100 ≤ log c/(m:ℝ) := by
    rw [le_div_iff₀ hm']
    linarith only [high hm hH,hm']
  change recovery (1/(m:ℝ))/2*(log c-log a) + (log a-log (radical a))/(13*ratio (order m)) + second a/32 <
    1/2*log (radical (b*c)) + (1201/100)*log c/(m:ℝ)
  rcases le_total a b with hab|hab
  · have h := any_side ⟨a,b,c,ha,hab,hsum,hcop.symm⟩ 0 hm hH
    change recovery (1/(m:ℝ))/2*(log c-log a) + (log a-log (radical a))/(13*ratio (order m)) + second a/32 <
      1/2*log (radical (b*c)) + 12*log c/(m:ℝ) at h
    simp only [div_eq_mul_inv] at h hx ⊢
    linarith only [h,hx]
  · have h := any_side ⟨b,a,c,hb,hab,by omega,hcop⟩ 1 hm hH
    change 0 + (log a-log (radical a))/(13*ratio (order m)) + second a/32 <
      1/2*log (radical (b*c)) + 12*log c/(m:ℝ) at h
    have hgap : log c ≤ log a + 2 := by
      have hh := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < c))
        (show (c:ℝ) ≤ a*2 by exact_mod_cast (show c ≤ a*2 by omega))
      rw [Real.log_mul (by positivity) (by norm_num)] at hh
      exact hh.trans (add_le_add le_rfl (Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)))
    have hr : 0 ≤ recovery (1/(m:ℝ)) := (by norm_num : (0:ℝ) ≤ 1/8).trans (recovery_lo _)
    have hg : recovery (1/(m:ℝ))/2*(log c-log a) ≤ 1/2 := by
      linarith only [mul_le_mul_of_nonneg_left hgap hr,recovery_hi (1/(m:ℝ))]
    simp only [div_eq_mul_inv] at h hx hg ⊢
    linarith only [h,hx,hg]

#print axioms gap
end ABCHeight.Quad
