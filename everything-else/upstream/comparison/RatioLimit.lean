module

public import RatioBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-! The limiting constant is uniform in shape and number field. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix NumberField Filter Topology
open OAI.NumberTheory.Transcendence.Arith

variable {ζ : ℝ}

theorem bound_tendsto (hζ : 0 < ζ) : Tendsto (bound ζ) atTop (𝓝 (limiting ζ)) := by
  have he : Tendsto (fun h : ℝ => log 2 / (2*h)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hd : Tendsto (fun h : ℝ => 15*ζ/32 - log 2/(2*h)) atTop (𝓝 (15*ζ/32)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=15*ζ/32)).sub he
  rw [show limiting ζ = (10+ζ/2)/(15*ζ/32) by unfold limiting; field_simp; ring]
  exact tendsto_const_nhds.div hd (by positivity)

/-- The cutoff here depends only on ζ and β. -/
theorem rank_eventually (hζ : 0 < ζ) {β : ℝ} (hb : limiting ζ < β) :
    ∀ᶠ h : ℝ in atTop, ∀ {K : Type} [Field K] [NumberField K]
      {m n : Type} [Fintype m] [Fintype n] {X : Matrix m n K}
      {d : ℕ} {g : Place K → ℝ}, Menu X d ζ h g → 0 < X.rank → (X.rank:ℝ)/d < β := by
  filter_upwards [(bound_tendsto hζ).eventually (gt_mem_nhds hb)] with h hh
  intro K _ _ m n _ _ X d g A hr
  exact lt_of_le_of_lt (A.rank_bound hr) hh

/-- This also covers simultaneous changes in all dimensions, the
number field, and ζ itself, with ζ approaching a positive limit. -/
theorem limiting_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {m n : ι → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    {X : ∀ i, Matrix (m i) (n i) (K i)} {d : ι → ℕ} {g : ∀ i, Place (K i) → ℝ}
    {z h : ι → ℝ} {β : ℝ} (hζ : 0 < ζ) (hz : Tendsto z l (𝓝 ζ)) (hh : Tendsto h l atTop)
    (hX : ∀ᶠ i in l, Menu (X i) (d i) (z i) (h i) (g i) ∧ 0 < (X i).rank)
    (hb : Tendsto (fun i => ((X i).rank:ℝ)/d i) l (𝓝 β)) :
    β ≤ limiting ζ := by
  have he : Tendsto (fun i => log 2/(2*h i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hh.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hd : Tendsto (fun i => 15*z i/32 - log 2/(2*h i)) l (𝓝 (15*ζ/32)) := by
    simpa only [sub_zero] using ((hz.const_mul 15).div_const 32).sub he
  have hn : Tendsto (fun i => 10+z i/2) l (𝓝 (10+ζ/2)) :=
    (hz.div_const 2).const_add 10
  rw [show limiting ζ = (10+ζ/2)/(15*ζ/32) by unfold limiting; field_simp; ring]
  refine le_of_tendsto_of_tendsto hb (hn.div hd (by positivity)) ?_
  exact hX.mono (fun _ hi => hi.1.rank_bound hi.2)

#print axioms rank_eventually
#print axioms limiting_le
end ABCHeight.Ratio
