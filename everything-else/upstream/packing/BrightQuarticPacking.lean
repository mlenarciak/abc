import BrightRate16
import BrightCovered

/-!
# Translative packing bounds from the sixteen-coordinate certificate
-/

noncomputable section
open Real Filter

namespace BrightABC.Quantile.Quartic

theorem centers : Translate.Input (2 / exp 1.057994084) := by
  obtain ⟨_, hh, he⟩ := witness (g := 0.057994084) le_rfl
  rw [show (1 : ℝ) + 0.057994084 = 1.057994084 by norm_num] at he
  exact Translate.entropy hh he

theorem covered : Translate.Covered (2 / exp 1.057994084) :=
  centers.covered (by positivity)

lemma exponential_lower : 2.880586974 < exp 1.057994084 := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg
    (by norm_num : (0 : ℝ) ≤ 1.057994084) 15)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma numerical_packing : 2 / exp 1.057994084 < 0.694302939 := by
  rw [div_lt_iff₀ (exp_pos _)]
  linarith [exponential_lower]

theorem uniform_covered : ∀ᶠ n : ℕ in Filter.atTop, Translate.Occupied n 0.694302939 := by
  let D := 2 / exp 1.057994084
  have hp : 0 < D := by unfold D; positivity
  have hh := covered (0.694302939 / D) ((one_lt_div hp).mpr numerical_packing)
  rw [show 2 / exp 1.057994084 * (0.694302939 / D) = 0.694302939 from
    (show D * (0.694302939 / D) = 0.694302939 by field_simp)] at hh
  exact hh

end BrightABC.Quantile.Quartic
