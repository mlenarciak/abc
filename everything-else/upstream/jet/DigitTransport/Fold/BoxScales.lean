module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Params
public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import DigitTransport.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ABC.Assembly.Setup
import DigitSchedule

@[expose] public section

namespace OAI.NumberTheory.ABC.DigitTransport.Fold

open ABC.Transport

/-- Scales on the geometric grid. We work with *log* sizes as in
`ABC.Transport.Box`. -/
structure Plan (p : Params) where
  start : ℝ
  hub : ℝ
  far : ℝ
  pad : ℝ
  grid_hub : ∃ j, hub = Expansion.level p.s start j
  grid_far : ∃ j, far = Expansion.level p.s hub j
  grid_pad : ∃ j, pad = Expansion.level p.s hub j
  bounds :
    start = 88000000000000000000000000 * (p.s : ℝ) ^ 35 * p.W^5 * packetScale p.s ∧
    1152000000000000000000000000000000 * (p.s : ℝ) ^ 42 * p.W^6 * packetScale p.s + 72000000000000000000000000000000 * (p.s : ℝ) ^ 41 * p.W^6 * packetScale p.s ≤ hub ∧
    hub ≤ 1152000000000000000000000000000000 * (p.s : ℝ) ^ 42 * p.W^6 * packetScale p.s + 288000000000000000000000000000000 * (p.s : ℝ) ^ 41 * p.W^6 * packetScale p.s ∧
    10 * p.H / p.k ≤ far ∧ far ≤ 2 * (10 * p.H / p.k) ∧
    p.X ^ 100 ≤ pad ∧ pad ≤ 2 * p.X ^ 100

/-- Put the scales on the grid. -/
theorem plan (p : Params) : Nonempty (Plan p) := by
  obtain ⟨B,gB,Blo,Bhi⟩ := hub_on_grid (s := p.s) p.s_lo p.W_lo
  have hP := packetScale_pos p.s
  have := p.W_pos
  have hB : 0 < B := lt_of_lt_of_le (by have := p.s_pos; positivity) Blo
  obtain ⟨F, gF, Flo, Fhi⟩ := ABC.Assembly.exists_grid_scale (x := 10 * p.H / p.k)
    p.one_le_s hB (by scl only [p.bounds, Bhi, packetScale_le p.s_lo, hP])
  obtain ⟨L, gL, Llo, Lhi⟩ := ABC.Assembly.exists_grid_scale (x := p.X ^ 100)
    p.one_le_s hB (by scl only [p.bounds, Bhi, packetScale_le p.s_lo, hP])
  exact ⟨⟨_, B, F, L, gB, gF, gL, rfl, Blo, Bhi, Flo, Fhi, Llo, Lhi⟩⟩

end OAI.NumberTheory.ABC.DigitTransport.Fold
