module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/
public import DigitTransport.ScalePower
public import OAI.NumberTheory.ABC.Polar.Moments

@[expose] public section
namespace OAI.NumberTheory.ABC.DigitTransport
namespace Scale

/-- Aperture at most one quarter. -/
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (by norm_num : (4:ℝ) ≤ 1000000).trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ σ.S_gt_one.le))

theorem inv_a (σ : Scale) : 1 / σ.a = 1000000 * σ.S ^ 3 := by
  simp [a]

end Scale

namespace Assembly
/-- Compatible multiplicity parameters, with subexponential growth
in `T`. (The square is just a convenient polynomial.) -/
structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ σ.gamma * σ.n * q

end Assembly
end OAI.NumberTheory.ABC.DigitTransport
