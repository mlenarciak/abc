import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
Parallel sections of the convolution of a cube indicator with itself.
After projection the section integral is an autocorrelation. The lemma
below bounds it by the central value for any square-integrable profile.
-/

namespace CentralSection

open MeasureTheory

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
  {μ : Measure G} [μ.IsAddLeftInvariant]

/-- The autocorrelation of a real function is maximal at zero. -/
theorem autocorrelation (f : G → ℝ) (z : G)
    (hf : Integrable (fun x => f x ^ 2) μ)
    (hc : Integrable (fun x => f x * f (z + x)) μ) :
    (∫ x, f x * f (z + x) ∂μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  have ht : Integrable (fun x => f (z + x) ^ 2) μ :=
    (hf.mono_measure (map_add_left_eq_self μ z).le).comp_measurable
      (measurable_const.add measurable_id)
  have he : (∫ x, f (z + x) ^ 2 ∂μ) = ∫ x, f x ^ 2 ∂μ :=
    integral_add_left_eq_self (fun x => f x ^ 2) z
  have hi : (∫ x, f x * f (z+x) + f x * f (z+x) ∂μ) ≤
      ∫ x, f x ^ 2 + f (z+x) ^ 2 ∂μ := by
    apply integral_mono (hc.add hc) (hf.add ht)
    intro x
    dsimp
    nlinarith only [sq_nonneg (f x - f (z+x))]
  rw [integral_add hc hc, integral_add hf ht, he] at hi
  linarith

end CentralSection

#print axioms CentralSection.autocorrelation
