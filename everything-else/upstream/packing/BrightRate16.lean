import BrightWeights16
import BrightQuartic

/-!
# Certified exponent for the quartic tilt
-/

noncomputable section
open Real MeasureTheory

namespace BrightABC.Quantile.Quartic

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def logs : Fin 16 → ℝ :=
  ![-3.838739518822,
   -7.224906643612,
   -9.086808223920,
   -10.380618121768,
   -11.378038782962,
   -12.191038432196,
   -12.877223924079,
   -13.470633743929,
   -13.993864823803,
   -14.461211338980,
   -14.883828398044,
   -15.269210759683,
   -15.623917841692,
   -15.951539727113,
   -16.256702766247,
   -16.545223721465]

def dyadic : Fin 16 → ℕ :=
  ![6,
   11,
   14,
   15,
   17,
   18,
   19,
   20,
   21,
   21,
   22,
   23,
   23,
   24,
   24,
   24]

def displacement : Fin 16 → Fr :=
  ![⟨2947855369, 10760355369, by decide +kernel⟩,
   ⟨119969636, 364110261, by decide +kernel⟩,
   ⟨208453967, 452594592, by decide +kernel⟩,
   ⟨163359, 9928984, by decide +kernel⟩,
   ⟨122069647, 366210272, by decide +kernel⟩,
   ⟨80706671, 324847296, by decide +kernel⟩,
   ⟨82976047, 327116672, by decide +kernel⟩,
   ⟨117284271, 361424896, by decide +kernel⟩,
   ⟨184222127, 428362752, by decide +kernel⟩,
   ⟨4859683, 53687808, by decide +kernel⟩,
   ⟨107691439, 351832064, by decide +kernel⟩,
   ⟨234485167, 478625792, by decide +kernel⟩,
   ⟨18311459, 67139584, by decide +kernel⟩,
   ⟨239691183, 483831808, by decide +kernel⟩,
   ⟨112444847, 356585472, by decide +kernel⟩,
   ⟨23074223, 267214848, by decide +kernel⟩]

def logScaled : Fin 16 → Fr :=
  ![⟨160071782989, 500000000000, by decide +kernel⟩,
   ⟨99928086297, 250000000000, by decide +kernel⟩,
   ⟨7715653841, 12500000000, by decide +kernel⟩,
   ⟨2073698779, 125000000000, by decide +kernel⟩,
   ⟨202731645319, 500000000000, by decide +kernel⟩,
   ⟨71402705551, 250000000000, by decide +kernel⟩,
   ⟨292572511121, 1000000000000, by decide +kernel⟩,
   ⟨392309872071, 1000000000000, by decide +kernel⟩,
   ⟨562225972997, 1000000000000, by decide +kernel⟩,
   ⟨4743972891, 50000000000, by decide +kernel⟩,
   ⟨91352394889, 250000000000, by decide +kernel⟩,
   ⟨673174398717, 1000000000000, by decide +kernel⟩,
   ⟨79616829177, 250000000000, by decide +kernel⟩,
   ⟨683992612087, 1000000000000, by decide +kernel⟩,
   ⟨378829572953, 1000000000000, by decide +kernel⟩,
   ⟨18061723547, 200000000000, by decide +kernel⟩]

lemma log_cert : ∀ i, (logScaled i).le ((displacement i).series 17 0) := by
  decide +kernel

lemma weight_log (i : Fin 16) : logs i ≤ log (weights.r (degree i)) := by
  have he : (displacement i).val = 1 - (weights.r (degree i) * 2 ^ dyadic i)⁻¹ := by
    fin_cases i <;> norm_num [displacement, Fr.val, weights, r, initial, degree, dyadic]
  have hu : 0 ≤ (displacement i).val := by
    fin_cases i <;> norm_num [displacement, Fr.val]
  refine le_trans ?_
    (Mass.log_lower _ _ _ _ (weights.pos (degree i)) he hu (log_cert i))
  fin_cases i <;> norm_num [logs, dyadic, logScaled, Fr.val]

lemma partition_log : log weights.Z ≤ 0.022168613873 := by
  have hh := Mass.log_upper weights.Z ⟨-11208081743, 500000000000, by decide +kernel⟩ ⟨-22168613873, 1000000000000, by decide +kernel⟩
    (by norm_num [weights]) (by norm_num [weights, Fr.val]) (by decide +kernel)
  exact hh.trans (by norm_num [Fr.val])

lemma cost_log : log 0.895036358000 ≤ -0.110890938050 := by
  have hh := Mass.log_upper 0.895036358000 ⟨52481821, 500000000, by decide +kernel⟩ ⟨2217818761, 20000000000, by decide +kernel⟩
    (by norm_num) (by norm_num [Fr.val]) (by decide +kernel)
  exact hh.trans (by norm_num [Fr.val])

lemma rate : Compress.rate weights degree a ≤ 0.109709215 := by
  have hh : ∑ i, a i * logs i ≤ ∑ i, a i * log (weights.r (degree i)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (weight_log i) (a_pos i).le
  exact (sub_le_sub partition_log hh).trans (by norm_num [a, logs, Fin.sum_univ_succ])

lemma cost :
    (∫ t in (0 : ℝ)..1, costCode.val t) - ∑ i, data.tests.weight law i * rho i ≤
      0.895036358000 := by
  have hh : ∑ i, (lower i).val * rho i ≤ ∑ i, data.tests.weight law i * rho i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (lower_bound i) (rho_pos i).le
  exact (sub_le_sub cost_integral hh).trans
    (by norm_num [lower, Fr.val, rho, Fin.sum_univ_succ])

theorem witness {g : ℝ} (hg : g ≤ 0.057994084) :
    ∃ H, EntropyInput H (Compress.rate weights degree a) ∧
      exp (1 - H + Compress.rate weights degree a) ≤ 2 / exp (1 + g) :=
  valid.witness
    (data.block law weights degree lengths a_pos rho_pos separation) rho_lt
    entropyCode.continuous costCode.continuous entropy_bound cost_bound entropy_integral
    cost (by linarith [rate, cost_log])

theorem sharp : DensityInput (2 / exp 1.057994084) := by
  obtain ⟨_, hh, he⟩ := witness (g := 0.057994084) le_rfl
  rw [show (1 : ℝ) + 0.057994084 = 1.057994084 by norm_num] at he
  exact hh.density he

theorem packing : DensityInput packingBase := by
  obtain ⟨_, hh, he⟩ := witness (g := 0.05799) (by norm_num)
  rw [show (1 : ℝ) + 0.05799 = 1.05799 by norm_num, div_eq_mul_inv, ← exp_neg] at he
  exact hh.density he

end BrightABC.Quantile.Quartic
