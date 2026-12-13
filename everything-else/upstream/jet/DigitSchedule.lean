module

public import AspectScale

public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import all OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
A revised schedule for OpenAI's box expansion at commit 0a7d702.
In the bounds of ExpansionScheduleProof.lean, the coarse overhead
is paid at the lower scale s^32, independently of the actual initial
box L. The actual strip still has the full exponent L / 16.
The proof uses the private pointwise estimates in that file.
-/
noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport

open Transport.Expansion Real

/-- Use the next grid point rather than the coarse doubling bound. -/
public theorem hub_on_grid {s w : ℝ} (hs : 10^10 ≤ s) (hw : 100 ≤ w) :
    ∃ B, (∃ j : ℕ, B = level s (88000000000000000000000000 * s^35 * w^5 * packetScale s) j) ∧
       1152000000000000000000000000000000*s^42*w^6*packetScale s+72000000000000000000000000000000*s^41*w^6*packetScale s ≤ B ∧ B ≤ 1152000000000000000000000000000000*s^42*w^6*packetScale s + 288000000000000000000000000000000*s^41*w^6*packetScale s := by
  have hP := packetScale_pos s
  let r := 1 + 1 / (8*s)
  let u := 88000000000000000000000000 * s^35 * w^5 * packetScale s
  let x := 1152000000000000000000000000000000*s^42*w^6*packetScale s+72000000000000000000000000000000*s^41*w^6*packetScale s
  have wp : 0 < w := by linarith
  have sp : 0 < s := by linarith
  have up : 0 < u := by unfold u; positivity
  have ux : u ≤ x := by unfold u x; scl only [hs,hw,hP]
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  obtain ⟨j,h,h'⟩ := exists_nat_pow_near ((one_le_div up).mpr ux) hr
  refine ⟨_,⟨j+1,rfl⟩,((div_lt_iff₀ up).mp h').le,?_⟩
  change r^(j+1)*u ≤ _
  rw [pow_succ', mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ up).mp h) (by linarith : 0 ≤ r)).trans ?_
  unfold r x
  have hh : s^41*w^6*packetScale s ≤ 8*s^42*w^6*packetScale s := by scl only [hs,hw,hP]
  field_simp
  linarith

/-- Only the target leg uses k rather than X for the cost. The two
logarithmic inequalities here expose the needed digit threshold. -/
public theorem hub_bounds {s w L k : ℝ} (hs : 10^10 ≤ s) (hw : 100 ≤ w)
    (lo : 1152000000000000000000000000000000*s^42*w^6*packetScale s+72000000000000000000000000000000*s^41*w^6*packetScale s ≤ L) (hi : L ≤ 1152000000000000000000000000000000*s^42*w^6*packetScale s + 288000000000000000000000000000000*s^41*w^6*packetScale s)
    (hk : exp (72000000000000000000000000000000 * (s^42+s^41) * w^6 * packetScale s) ≤ k) :
    exp (L / 16 + s^32) ≤ k / s^8 ∧
    2 * exp (-L / 16 + s^32) ≤ exp (-(72000000000000000000000000000000*s^42*w^6*packetScale s)) / 7 := by
  have wp : 0 < w := by linarith
  have sp : 0 < s := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ exp (L/16 + s^32) * exp (s^8) :=
        mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le
      _ ≤ exp (72000000000000000000000000000000 * (s^42+s^41) * w^6 * packetScale s) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have h1 : 16*s^32 ≤ s^41*w^6*packetScale s := by scl only [hs,hw,packetScale_one s]
        have h2 : 16*s^8 ≤ s^41*w^6*packetScale s := by scl only [hs,hw,packetScale_one s]
        field_simp
        linarith only [hi,h1,h2,mul_pos (mul_pos (pow_pos sp 41) (pow_pos wp 6)) (packetScale_pos s)]
      _ ≤ k := hk
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 7),mul_right_comm]
    calc
      _ ≤ exp 13 * exp (-L/16 + s^32) :=
        mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (13:ℝ)]) (exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have h1 : 32*s^32 ≤ s^41*w^6*packetScale s := by scl only [hs,hw,packetScale_one s]
        have h2 : 416 ≤ s^41*w^6*packetScale s := by scl only [hs,hw,packetScale_one s]
        field_simp
        linarith only [lo,h1,h2,mul_pos (mul_pos (pow_pos sp 41) (pow_pos wp 6)) (packetScale_pos s)]

end OAI.NumberTheory.ABC.DigitTransport
