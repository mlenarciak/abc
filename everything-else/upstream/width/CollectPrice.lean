module

public import CollectBound
public import LogPrice
import all CollectBound
import all LogPrice
import all OAI.NumberTheory.ABC.HeightPrice.Offers
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic

/-!
Sharp common bound in terms of the two generating functions.
OpenAI, openai/math 0a7d702, HeightPrice/Menu (Apache-2.0) is used
for the height obstruction formalism.
-/

public section
noncomputable section

namespace ABCHeight.Tilt.Collect

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] [NumberField K] [Finite X]
variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}
variable {T U : X → K} {h p ζ θ q t : ℝ}

lemma combined_mean {a b : Place K → ℝ} {A B : ℝ} (ha : HasMean a A) (hb : HasMean b B)
    (θ q : ℝ) :
    HasMean (fun v => combined v θ q (a v) (b v)) ((1 - θ)*A + θ*B + overhead θ q) :=
  ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)

theorem bound_from_combined (ho : ArchOnly H)
    {a b : Place K → ℝ} {μ F : ℝ} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hb : ∀ v, Bound v T (b v))
    (hy : ∀ v, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T-Y) (a v))
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hq : 0 ≤ q) (ht : 1 ≤ t)
    (hm : HasMean (fun v => combined v θ q (a v) (b v)) μ)
    (hμ : μ < 0) (hF : log (1+t*exp (-F)) ≤ θ * log t) :
    H.val L T ≤ ↑(p + Flat.width s*F) := by
  by_contra! hc
  have hT : T ≠ 0 := fun he => by simp [he] at hc
  have hp := H.val_eq_real L hT
  rw [hp, WithBot.coe_lt_coe] at hc
  obtain ⟨δ,hd,hsave⟩ := cut_saving_collect hs hL hθ ht hp hF hc
  obtain ⟨n,hn⟩ := (height ho hs hL hi hp hm hμ hd).exists
  apply hn
  intro v
  rcases le_total (a v) (b v) with hv | hv
  · obtain ⟨Y,hc',hE⟩ := hy v
    exact ⟨cut T Y n θ, hsave Y hc' n, cut_norm_collect hE (hb v) hv hq n⟩
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero]
    refine ((hb v).pow n).mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have hh := Gauge.arch_nonneg v (overhead_nonneg hθ.le hq)
    unfold combined
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ'), hh]

/-- Both tilts are explicit, and the contribution from cardinality is
exactly one half of the logarithm of the number of entries. -/
theorem variational (ho : ArchOnly H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {a : Place K → ℝ} {b F : ℝ}
    (ha : Gauge.Light a)
    (hT : ∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v b))
    (hy : ∀ v : Place K, ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T-Y) x) ≤ exp (a v))
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hq : 0 ≤ q) (ht : 1 ≤ t)
    (hμ : (1-θ)*Gauge.mean a + θ*b + log (Nat.card X)/2 + overhead θ q < 0)
    (hF : log (1+t*exp (-F)) ≤ θ * log t) :
    H.val L T ≤ ↑(p + Flat.width s*F) := by
  let e := log (Nat.card X)/2
  have he : log (Nat.card X) ≤ 2*e := by unfold e; linarith
  refine bound_from_combined ho hs hL (fun x => ?_) (fun v => bound_entries (hT v) he)
    (fun v => ?_) hθ hθ' hq ht (combined_mean (ha.hasMean.add (hasMean_arch e))
      ((hasMean_arch b).add (hasMean_arch e)) θ q) ?_ hF
  · exact (FinPlace.isIntegral_iff _).mpr fun v => by simpa [ga_fin] using hT (.fin v) x
  · obtain ⟨Y,hy₁,hy₂⟩ := hy v
    exact ⟨Y, hy₁, bound_entries hy₂ he⟩
  · unfold e
    linarith only [hμ]

#print axioms variational

end ABCHeight.Tilt.Collect
