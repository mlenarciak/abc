import WeightedDefs

namespace WeightedABC

open UniqueFactorizationMonoid

/-- The nonnegative square root of the kernel costs at most two powers of the height. -/
theorem sqrt_kernel_le {r s : ℕ} (hrs : Allowed r s) :
    Real.sqrt (D r s : ℝ) ≤ 2*(r : ℝ)^2 := by
  have hs := hrs.1
  have hsr := hrs.2.1
  have hD : D r s ≤ r^4 + s^4 := kernel_le r s (by positivity)
  have hle : s^4 ≤ r^4 := Nat.pow_le_pow_left hsr.le 4
  have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ (D r s : ℝ) by positivity)
  have bound : (D r s : ℝ) ≤ 2*(r:ℝ)^4 := by
    exact_mod_cast (show D r s ≤ 2*r^4 by omega)
  nlinarith [sq_nonneg ((r:ℝ)^2), Real.sqrt_nonneg (D r s : ℝ),
    sq_nonneg (Real.sqrt (D r s : ℝ) - (r:ℝ)^2)]

/-- The real-variable step from a four-mark chart to the project's exact abc statement. -/
theorem abc_of_charts (charts : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c → 2<c →
    ∃ r s, Allowed r s ∧ c≤2*r ∧ r≤2*c ∧ J r s ≤ (8*c)*radical (a*b*c))
    (test : Pointwise) : Iut.ClassicalABC := by
  intro ε hε
  let δ := ε/(1+ε)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hex : (1-δ)*(1+ε) = 1 := by dsimp [δ]; field_simp; ring
  obtain ⟨K,hK,htest⟩ := test δ hδ
  let C := max 2 (2*(32*K)^(1+ε))
  refine ⟨C, ?_⟩
  intro a b c ha hb hab hc
  let R : ℝ := ((radical (a*b*c) : ℕ) : ℝ)
  have hR : 0 < R := by dsimp [R]; exact_mod_cast Nat.radical_pos _
  have hR1 : 1 ≤ R := by dsimp [R]; exact_mod_cast Nat.radical_pos (a*b*c)
  by_cases hsmall : c ≤ 2
  · have hre : 1 ≤ R^(1+ε) := Real.one_le_rpow hR1 (by positivity)
    have hC : 2 ≤ C := le_max_left _ _
    change (c:ℝ) ≤ C*R^(1+ε)
    exact (by exact_mod_cast hsmall : (c:ℝ) ≤ 2).trans
      (hC.trans (le_mul_of_one_le_right (by linarith) hre))
  obtain ⟨r,s,hrs,hcr,_,hj⟩ := charts a b c ha hb hab hc (by omega)
  have hrn : 0 < r := lt_trans hrs.1 hrs.2.1
  have hr : 0 < (r:ℝ) := by exact_mod_cast hrn
  have hcr' : (c:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hcr
  have hj' : (J r s : ℝ) ≤ 8*(c:ℝ)*R := by dsimp [R]; exact_mod_cast hj
  have hj'' : (J r s : ℝ) ≤ 16*(r:ℝ)*R :=
    hj'.trans (by nlinarith [mul_le_mul_of_nonneg_right hcr' hR.le])
  have hsqrt := sqrt_kernel_le hrs
  have hw : W r s ≤ (16*(r:ℝ)*R) * (2*(r:ℝ)^2) := by
    unfold W
    exact mul_le_mul hj'' hsqrt (Real.sqrt_nonneg _) (by positivity)
  have hbound : (r:ℝ)^(1-δ) ≤ 32*K*R := by
    apply le_of_mul_le_mul_right (a := (r:ℝ)^3) _ (by positivity)
    calc
      (r:ℝ)^(1-δ) * (r:ℝ)^3 = (r:ℝ)^(4-δ) := by
        rw [show (4:ℝ)-δ = 1-δ+3 by ring, Real.rpow_add hr]
        norm_num
      _ ≤ K * W r s := htest r s hrs
      _ ≤ K * ((16*(r:ℝ)*R) * (2*(r:ℝ)^2)) := mul_le_mul_of_nonneg_left hw hK.le
      _ = 32*K*R * (r:ℝ)^3 := by ring
  have hup := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hbound (by positivity : 0 ≤ 1+ε)
  rw [← Real.rpow_mul hr.le, hex, Real.rpow_one, Real.mul_rpow (by positivity) hR.le] at hup
  change (c:ℝ) ≤ C * R^(1+ε)
  calc
    (c:ℝ) ≤ 2*(r:ℝ) := hcr'
    _ ≤ 2*((32*K)^(1+ε)*R^(1+ε)) := by gcongr
    _ = (2*(32*K)^(1+ε))*R^(1+ε) := by ring
    _ ≤ C*R^(1+ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end WeightedABC
