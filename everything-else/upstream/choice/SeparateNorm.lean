module

public import CollectEntropy
import all CollectBound
import all OAI.NumberTheory.ABC.HeightPrice.Offers
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ABC.HeightPrice.Height
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic

/-!
A sharpening in the norm convention of the placewise choice proposition,
OpenAI, The abc conjecture, Section 9. Unlike the entrywise version, Y has
a local norm bound separate from that of the error.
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
variable {T U : X → K} {a b θ p σ h : ℝ}

lemma separate_norm (hθ : 0 < θ) (hu : θ ≤ 1/2)
    {v : Place K} (hE : Bound v (T-U) a) (hY : Bound v U b)
    (hab : a ≤ b) (n : ℕ) :
    Bound v (tpow T n - cut T U n θ)
      (n * ((1-θ)*a + θ*b + Gauge.arch v (entropy θ))) := by
  have he := tpow_split (T - U) U n θ
  rw [sub_add_cancel] at he
  rw [he, cut, add_sub_cancel_right]
  cases v with
  | fin v =>
    rw [ga_fin, add_zero, show (1 - θ) * a + θ * b = a + θ * (b - a) by ring]
    exact fin_low n θ v (sub_nonneg.mpr hab) hE (by rw [show a+(b-a) = b by ring]; exact hY)
  | inf w =>
    have hp : 0 < 1-θ := by linarith
    have hl := log_nonneg (show 1 ≤ (1-θ)/θ from (le_div_iff₀ hθ).mpr (by linarith))
    let q := b - a + log ((1-θ)/θ)
    have hq : 0 ≤ q := add_nonneg (sub_nonneg.mpr hab) hl
    have hid : a + θ*q + log (1 + exp (b-a-q)) = (1-θ)*a + θ*b + entropy θ := by
      rw [show b-a-q = -log ((1-θ)/θ) by unfold q; ring, exp_neg,
        exp_log (by positivity), show 1+((1-θ)/θ)⁻¹ = (1-θ)⁻¹ by
          rw [inv_div]; field_simp; ring, log_inv]
      unfold entropy q
      rw [log_div hp.ne' hθ.ne']
      ring
    rw [ga_inf, ← hid]
    exact low_bound (d := b-a) n θ w hq hE (by rw [show a+(b-a) = b by ring]; exact hY)

theorem separate_integral (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hi : ∀ x, IsIntegral ℤ (T x))
    {A B : Place K → ℝ} (hA : Gauge.Light A) (hB : Gauge.Light B)
    (hab : ∀ v, A v ≤ B v)
    (hy : ∀ v : Place K, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T-Y) (A v) ∧ Bound v Y (B v))
    (hθ : 0 < θ) (hu : θ ≤ 1/2)
    (hμ : (1-θ)*mean A + θ*mean B + entropy θ < 0) :
    H.val L T ≤ ↑(p + Flat.width s*(entropy θ/θ)) := by
  by_contra! hc
  have hT : T ≠ 0 := fun he => by simp [he] at hc
  have hp := H.val_eq_real L hT
  rw [hp, WithBot.coe_lt_coe] at hc
  obtain ⟨t, ht, he⟩ := price_tilt hθ (by linarith)
  obtain ⟨δ, hd, hsave⟩ := cut_saving_collect hs hL hθ ht hp he.le hc
  have hm := ((hA.hasMean.const_mul (1-θ)).add (hB.hasMean.const_mul θ)).add
    (hasMean_arch (entropy θ))
  obtain ⟨n, hn⟩ := (OAI.NumberTheory.ABC.HeightPrice.height ho hs hL hi hp hm hμ hd).exists
  apply hn
  intro v
  obtain ⟨Y, hY, hE, hU⟩ := hy v
  exact ⟨cut T Y n θ, hsave Y hY n, separate_norm hθ hu hE hU (hab v) n⟩

open scoped nonZeroDivisors

lemma clear_tensor (T : X → K) : ∃ c : K, c ≠ 0 ∧ ∀ x, IsIntegral ℤ ((c • T) x) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ T
  refine ⟨algebraMap (𝓞 K) K (b : 𝓞 K), ?_, fun x => ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr
      (nonZeroDivisors.ne_zero b.property)
  · obtain ⟨a, ha⟩ := hb x
    rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, ← ha]
    exact a.property

theorem separate (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {A B : Place K → ℝ} (hA : Gauge.Light A) (hB : Gauge.Light B)
    (hab : ∀ v, A v ≤ B v)
    (hy : ∀ v : Place K, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T-Y) (A v) ∧ Bound v Y (B v))
    (hθ : 0 < θ) (hu : θ ≤ 1/2)
    (hμ : (1-θ)*mean A + θ*mean B + entropy θ < 0) :
    H.val L T ≤ ↑(p + Flat.width s*(entropy θ/θ)) := by
  obtain ⟨c,hc,hi⟩ := clear_tensor T
  have hc' := Gauge.hasMean_log (P := Place K) c
  have hca := hc'.add hA.hasMean
  have hcb := hc'.add hB.hasMean
  refine le_trans (b := H.val L (c • T)) ?_ (separate_integral ho hs hL hi hca.1 hcb.1
    (fun v => add_le_add le_rfl (hab v)) ?_ hθ hu ?_)
  · simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using fee_smul_le H L c⁻¹ (c • T)
  · intro v
    obtain ⟨Y,hY,hE,hU⟩ := hy v
    have hh := (Real.le_exp_log (v.abv c))
    refine ⟨c • Y, (fee_smul_le H L c Y).trans hY, ?_, hU.smul hh⟩
    rw [← smul_sub]
    exact hE.smul hh
  · simpa only [hca.eq, hcb.eq, zero_add] using hμ

end ABCHeight.Tilt.Collect
