module

public import PriceTilt
public import NormTilt
public import OAI.NumberTheory.ABC.HeightPrice.Height
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import all OAI.NumberTheory.ABC.HeightPrice.Offers
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A logarithmic price loss under precisely OpenAI's entrywise menu assumptions.
Adapted from openai/math 0a7d702, HeightPrice/Menu under Apache-2.0.
The two constant losses in the power split are replaced by exponential tilts.
-/

public section
noncomputable section

namespace ABCHeight.Tilt

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] [NumberField K] [Finite X]
variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}
variable {T U : X → K} {h p ζ : ℝ}

lemma seven_halves : 5/4 < log (7/2) := by
  have he : exp 5 < (7/2:ℝ)^4 := by
    rw [show (5:ℝ) = ((5:ℕ):ℝ)*1 by norm_num, exp_nat_mul]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _)
      (by norm_num)
  have hh := (lt_log_iff_exp_lt (by positivity)).mpr he
  rw [log_pow] at hh
  norm_num at hh
  linarith

lemma positive_margin (hz : 0 < ζ) :
    0 < ζ/25*log (7/2) - log (1+(1+7/2)*(ζ/90)) := by
  linarith only [mul_lt_mul_of_pos_left seven_halves hz,
    log_le_sub_one_of_pos (by positivity : 0 < 1+(1+7/2)*(ζ/90))]

omit [NumberField K] in
lemma cut_saving (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hz : 0 < ζ) (hp : H.val L T = ↑h) (hc : p + Flat.width s*log (90/ζ) < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : X → K, H.val L U ≤ ↑p → ∀ n : ℕ,
      H.val (L.pow n) (cut T U n (ζ/25)) ≤ ↑((n : ℝ)*h - n*δ) := by
  rcases (H.width_nonneg _ hs).eq_or_lt with hw | hw
  · rw [← hw, zero_mul, add_zero] at hc
    let g := h-p
    have hg : 0 < g := sub_pos.mpr hc
    refine ⟨ζ/25*g, by positivity, fun U hU n => ?_⟩
    have he := fee_sub hs hL hp.le (hU.trans (WithBot.coe_le_coe.mpr hc.le))
    have ht : toll s = 0 := by rw [toll, ← hw, zero_mul]
    rw [ht, add_zero] at he
    unfold cut
    refine (val_high n (ζ/25) hs hL hg.le he ?_).trans_eq ?_
    · rwa [show h-g = p by unfold g; ring]
    · rw [ht, add_zero, mul_sub]
  · have hh : p ≤ h + Flat.width s * log (ζ/90) := by
      rw [show ζ/90 = (90/ζ)⁻¹ by rw [inv_div], log_inv]
      linarith
    refine ⟨_, mul_pos hw (positive_margin hz), fun U hU n => ?_⟩
    exact cut_price hs hL hw (by positivity) (by norm_num) hp.le
      (hU.trans (WithBot.coe_le_coe.mpr hh)) n _

private theorem bound_entries {v : Place K} {T : X → K} {a e : ℝ}
    (h : ∀ x, v.abv (T x) ≤ exp a)
    (hcard : log (Nat.card X) ≤ 2*e) :
    Bound v T (a + Gauge.arch v e) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact h
  | inf w =>
    rw [ga_inf]
    have hN : (Nat.card X : ℝ) ≤ (exp e) ^ 2 := by
      rw [← exp_nat_mul]
      exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast; linarith))
    let := Fintype.ofFinite X
    rw [Bound, archEu, finsum_eq_sum_of_fintype]
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [add_comm, exp_add, mul_pow]
    calc
      _ ≤ ∑ _x : X, (exp a) ^ 2 := Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (w.val.nonneg _) (by
          simpa only [InfinitePlace.coe_apply, Place.abv_inf] using h x) _
      _ = Nat.card X * (exp a) ^ 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (sq_nonneg _)


theorem price_from_mixture (ho : ArchOnly H)
    {a b : Place K → ℝ} {μ : ℝ} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hb : ∀ v, Bound v T (b v))
    (hy : ∀ v, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T-Y) (a v))
    (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hm : HasMean (fun v => mix v (ζ/25) (a v) (b v)) μ)
    (hμ : μ < 0) : H.val L T ≤ ↑(p + Flat.width s*log (90/ζ)) := by
  by_contra! hc
  have hT : T ≠ 0 := fun he => by simp [he] at hc
  have hp := H.val_eq_real L hT
  rw [hp, WithBot.coe_lt_coe] at hc
  obtain ⟨δ,hd,hsave⟩ := cut_saving hs hL hz hp hc
  obtain ⟨n,hn⟩ := (height ho hs hL hi hp hm hμ hd).exists
  apply hn
  intro v
  rcases le_total (a v) (b v) with hv | hv
  · obtain ⟨Y,hc',hE⟩ := hy v
    exact ⟨cut T Y n (ζ/25), hsave Y hc' n, cut_norm hE (hb v) hv (by linarith) n⟩
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero]
    refine ((hb v).pow n).mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have hh : 0 ≤ Gauge.arch v (1/5) := by unfold Gauge.arch; split <;> norm_num
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1 - ζ/25), hh]

lemma mix_mean {a b : Place K → ℝ} {A B : ℝ} (ha : HasMean a A) (hb : HasMean b B) (θ : ℝ) :
    HasMean (fun v => mix v θ (a v) (b v)) ((1 - θ)*A + θ*B + 1/5) :=
  ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)

def LogMenu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {ζ h p : ℝ} {a : Place K → ℝ},
    s.Nonempty → L.supp ⊆ s →
    0 < ζ → ζ ≤ 1 → 16 ≤ ζ * h → log (Nat.card X) ≤ ζ * h / 8 →
    Gauge.Light a →
    Gauge.mean a ≤ -ζ * h / 2 →
    (∀ (v : Place K) x, v.abv (T x) ≤ exp (Gauge.arch v (10 * h))) →
    (∀ (v : Place K), ∃ Y, H.val L Y ≤ ↑p ∧ ∀ x, v.abv ((T - Y) x) ≤ exp (a v)) →
    H.val L T ≤ ↑(p + Flat.width s * log (90/ζ))

/-- OpenAI's entrywise menu assumptions give logarithmic loss. -/
theorem logarithmic (ho : ArchOnly H) : LogMenu H := by
  intro X _ s L T ζ h p a hs hL hz hz' hh hcard ha hmean hT hy
  have he : log (Nat.card X) ≤ 2*(ζ*h/16) := by linarith
  refine price_from_mixture ho hs hL (fun x => ?_) (fun v => bound_entries (hT v) he)
    (fun v => ?_) hz hz'
    (mix_mean (ha.hasMean.add (hasMean_arch (ζ*h/16)))
      ((hasMean_arch (10*h)).add (hasMean_arch (ζ*h/16))) (ζ/25)) ?_
  · exact (FinPlace.isIntegral_iff _).mpr fun v => by simpa [ga_fin] using hT (.fin v) x
  · obtain ⟨Y,hy₁,hy₂⟩ := hy v
    exact ⟨Y, hy₁, bound_entries hy₂ he⟩
  · linarith only [mul_le_mul_of_nonneg_left hmean (by linarith : 0 ≤ 1 - ζ/25),
      mul_le_mul_of_nonneg_right hz' (by linarith only [hh] : 0 ≤ ζ*h), hh]

#print axioms logarithmic

end ABCHeight.Tilt
