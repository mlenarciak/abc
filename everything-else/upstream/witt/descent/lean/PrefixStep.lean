import NormalizeExtraction
import Plans
import ABCHeight.Descent.Extraction

/-!
# Polynomial initial terms and Hasse extraction

The extraction statement is in raw integer degrees. Its normalized
consequence quantifies over all admissible polynomials in the family.
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

variable {v : Profile} {k N base r : ℕ} {f δ D B Ω : ℝ}

theorem Plan.advance (p : Plan v k N base f δ D B Ω) (hr : base < r) :
    PrefixStep (Attains v k N) r base f D B Ω := by
  intro X hx
  obtain ⟨_, K, inst, s, costs, ℓ, τ, P, hl, hP⟩ := hx
  obtain ⟨W, α, L, Q, hz, hw, hi, he, hq, hv, hm⟩ :=
    hP.extraction hl.origin.1 (shift base f r)
  refine ⟨divide W τ, ?_, ?_, ?_, p.payment hr hl hq hi hv hm⟩
  · rw [divide, hz, zero_div]
  · rw [divide, div_le_iff₀ hl.scale, mul_comm]
    exact hw
  intro i hit
  by_cases hn : i = 0
  · left
    rw [divide, hn, hz, zero_div]
  rcases he i hit with h | ⟨l, R, hR, hle⟩
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg h hl.scale.le)
  right
  refine ⟨l/τ, ⟨Nat.pos_of_ne_zero hn, K, inst, s, costs, ℓ, τ, R, hl, ?_⟩,
    div_le_div_of_nonneg_right hle hl.scale.le⟩
  rw [mul_div_cancel₀ _ hl.scale.ne']
  exact hR

end ABCHeight.Descent.Check
