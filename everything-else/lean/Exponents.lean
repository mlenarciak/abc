import Mathlib.Tactic

namespace QCurveDegree

/-- Finite logarithmic budget: L=log D, h the stable height, εL+C the total error. -/
theorem stable_height_bound {L h degreeLog θ ε C : ℝ}
    (lower : 2*h+(5/2:ℝ)*L ≤ degreeLog + ε*L + C)
    (upper : degreeLog ≤ (2*θ)*L) :
    h ≤ (θ-5/4+ε/2)*L+C/2 := by linarith only [lower,upper]

theorem strict_threshold (θ : ℝ) :
    θ-5/4 < 1/3 ↔ θ < 19/12 := by constructor <;> intro H <;> linarith

/-- The gap survives a concrete positive slope error. -/
theorem margin {θ : ℝ} (h : θ < 19/12) :
    ∃ η : ℝ, 0 < η ∧ θ-5/4+η ≤ 1/3-η := by
  refine ⟨(19/12-θ)/2, by linarith, by linarith⟩

theorem standard_budget (ε : ℝ) (hε : 0 ≤ ε) :
    (1/3:ℝ) < (2+ε)-5/4 := by linarith

/-- On an exceptional input the arithmetic certificate gives log x ≥ 2 log D − O(1).
The error in the archimedean height expansion may be bounded by e log x + C₁. -/
theorem discrepancy_bound {X L h e δ C₀ C₁ C₂ : ℝ}
    (he : e < 1/6) (hex : 2*L-C₀ ≤ X)
    (lower : (1/6-e)*X ≤ h+C₁) (upper : h ≤ (1/3-δ)*L+C₂) :
    (δ-2*e)*L ≤ C₁+C₂+(1/6-e)*C₀ := by
  have H := mul_le_mul_of_nonneg_left hex (sub_nonneg.mpr he.le)
  linarith only [H, lower, upper]

end QCurveDegree
#print axioms QCurveDegree.stable_height_bound
#print axioms QCurveDegree.strict_threshold
#print axioms QCurveDegree.margin
#print axioms QCurveDegree.standard_budget
#print axioms QCurveDegree.discrepancy_bound
