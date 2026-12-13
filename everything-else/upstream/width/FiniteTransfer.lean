module

public import CollectBound
public import OAI.NumberTheory.ABC.HeightPrice.Height
import all OAI.NumberTheory.ABC.Effective.Price.Transfer
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import Mathlib.Tactic

/-!
Congruence transfer for placed tensors with Euclidean height and log modulus.
Adapted from OpenAI's ABC/Effective/Price/Transfer at revision 0a7d702,
Apache-2.0. Only the finite places use a binary expansion.
-/

public section
noncomputable section

namespace ABCHeight.Tilt.Collect
open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice
open OAI.NumberTheory.ABC.Effective.Price

variable {K X : Type} [Field K] [NumberField K] [Finite X]
variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}
variable {T U : X → K} {h p b : ℝ} {M : ℕ}

local notation "up" => algebraMap (𝓞 K) K

lemma half_margin : log (1+4*exp (-log 4)) ≤ 1/2 * log 4 := by
  rw [exp_neg, exp_log (by norm_num)]
  norm_num
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  push_cast
  linarith

theorem finite_only (ho : ArchOnly H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (ha : ∀ w : InfinitePlace K, archEu w T ≤ exp b)
    (_hm : 0 < M) (hc : 2*b < log M)
    (hv : ∀ v : FinPlace K, ∃ U, H.val L U ≤ ↑p ∧
       ∀ x, v.abv ((T-U) x) ≤ v.abv (M:K)) :
    H.val L T ≤ ↑(p + Flat.width s*log 4) := by
  by_contra! h
  have hn : T ≠ 0 := fun he => by simp [he] at h
  have hp := H.val_eq_real L hn
  rw [hp, WithBot.coe_lt_coe] at h
  obtain ⟨δ,hd,hδ⟩ := cut_saving_collect hs hL (by norm_num) (by norm_num) hp half_margin h
  have hg := ((Gauge.light_log (P:=Place K) (M:K)).hasMean.const_mul (1/2:ℝ)).add
    (hasMean_arch (b-1/2*log M))
  have hg' : 1/2 * Gauge.mean (fun v : Place K => log (Gauge.abv v (M:K))) +
      (b-1/2*log M) < 0 := by
    rw [Gauge.product_formula]
    linarith
  obtain ⟨n,hf⟩ := (height ho hs hL hi hp hg hg' hd).exists
  apply hf
  rintro (w | w)
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero,ga_inf]
    change Bound (.inf w) _ (n * (1/2 * log (w (M:K)) + (b-1/2*log M)))
    rw [w.map_natCast, add_sub_cancel]
    exact Bound.pow (v := .inf w) (T := T) (a := b) (ha w) n
  · obtain ⟨U,hu,hv'⟩ := hv w
    refine ⟨cut T U n (1/2), hδ U hu n, ?_⟩
    rw [ga_fin,add_zero]
    have hE : Bound (.fin w) (T-U) (log (w.abv (M:K))) :=
      fun x => (hv' x).trans (le_exp_log _)
    have hT : Bound (.fin w) T 0 :=
      fun x => ((FinPlace.isIntegral_iff _).mp (hi x) w).trans_eq exp_zero.symm
    have hu' : w.abv (M:K) ≤ 1 :=
      (FinPlace.isIntegral_iff _).mp (isIntegral_natCast (R := ℤ) M) w
    have he := cut_bound hE hT (log_nonpos (w.abv.nonneg _) hu')
      (show (1:ℝ)/2 ≤ 1 by norm_num) n
    unfold blend at he
    rw [ga_fin, show (1:ℝ)-1/2 = 1/2 by norm_num, mul_zero, add_zero, add_zero] at he
    exact he

/-- The sum of log moduli only needs to exceed twice the Euclidean
log norm. The approximants may all differ. -/
theorem coarse_moduli (ho : ArchOnly H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ps : Finset ℕ} (hne : ps.Nonempty) (hprime : ∀ ℓ ∈ ps, Nat.Prime ℓ)
    {U : X → 𝓞 K} (V : ps → X → 𝓞 K)
    (ha : ∀ w : InfinitePlace K, archEu w (up ∘ U) ≤ exp b)
    (hc : 2*b < log (↑(∏ ℓ ∈ ps, ℓ) : ℝ))
    (hcongr : ∀ (ℓ : ps) x, (ℓ.val : 𝓞 K) ∣ U x - V ℓ x)
    (hcost : ∀ ℓ, H.val L (up ∘ V ℓ) ≤ ↑p) :
    H.val L (up ∘ U) ≤ ↑(p + Flat.width s*log 4) := by
  refine finite_only ho hs hL ?_ ha (Finset.prod_pos fun ℓ hℓ => (hprime ℓ hℓ).pos) hc ?_
  · intro x
    exact (FinPlace.isIntegral_iff _).mpr (fun v => v.abv_le_one (U x))
  · intro w
    obtain ⟨ℓ,e⟩ := abv_primes hne hprime w
    refine ⟨_, hcost ℓ, fun x => ?_⟩
    obtain ⟨z,hz⟩ := hcongr ℓ x
    rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply, ← map_sub, hz, map_mul, map_natCast,
      map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (w.abv_le_one z)).trans_eq e.symm

/-- For block length r the loss is width times log 4 divided by r. -/
theorem geometric_transfer (ho : ArchOnly H) (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ps : Finset ℕ} (hne : ps.Nonempty) (hprime : ∀ ℓ ∈ ps, Nat.Prime ℓ)
    {U : X → 𝓞 K} (V : ps → X → 𝓞 K) (hn : up ∘ U ≠ 0)
    (ha : ∀ w : InfinitePlace K, archEu w (up ∘ U) ≤ exp b)
    {r : ℕ} (hr : 0 < r)
    (hc : 2*(r*b) < log (↑(∏ ℓ ∈ ps, ℓ) : ℝ))
    (hcongr : ∀ (ℓ : ps) x, (ℓ.val : 𝓞 K) ∣ U x - V ℓ x) :
    ∃ ℓ : ps, H.val L (up ∘ U) ≤
      H.val L (up ∘ V ℓ) + ↑(Flat.width s*log 4 / (r:ℝ)) := by
  let c := Flat.width s*log 4 / (r:ℝ)
  let a := H.real L (up ∘ U)
  by_contra! h
  have he : ∃ p : ℝ, p < a-c ∧ ∀ ℓ, H.val L (up ∘ V ℓ) ≤ ↑p := by
    let : Nonempty (↥ps) := hne.to_subtype
    obtain ⟨ℓ,_,hle⟩ := Finset.exists_max_image (Finset.univ : Finset (↥ps))
      (fun ℓ => H.val L (up ∘ V ℓ)) Finset.univ_nonempty
    by_cases hz : up ∘ V ℓ = 0
    · refine ⟨a-c-1, by linarith, fun i => (hle i (Finset.mem_univ _)).trans ?_⟩
      simp [hz]
    · refine ⟨H.real L (up ∘ V ℓ), ?_, fun i =>
        (hle i (Finset.mem_univ _)).trans (H.val_le_real ..)⟩
      have hh := h ℓ
      rw [H.val_eq_real _ hn,H.val_eq_real _ hz, ← WithBot.coe_add, WithBot.coe_lt_coe] at hh
      unfold a c
      linarith only [hh]
  obtain ⟨p,hp,hV⟩ := he
  have high := coarse_moduli (p := r*p) ho hs ((L.supp_pow r).trans hL) hne hprime
    (U := tpow U r) (fun ℓ => tpow (V ℓ) r)
    (fun w => by
      rw [map_tpow,archEu_tpow, exp_nat_mul]
      exact pow_le_pow_left₀ (archEu_nonneg ..) (ha w) _) hc
    (fun ℓ => dvd_tpow (hcongr ℓ))
    (fun ℓ => by
      rw [map_tpow,H.val_tpow, ← nsmul_eq_mul,WithBot.coe_nsmul]
      exact nsmul_le_nsmul_right (hV ℓ) _)
  rw [map_tpow,fee_pow (H.val_eq_real _ hn),WithBot.coe_le_coe] at high
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hc' : c*r = Flat.width s*log 4 := div_mul_cancel₀ _ hr'.ne'
  unfold a at hp
  linarith only [high, hc', mul_lt_mul_of_pos_left hp hr']

#print axioms geometric_transfer

end ABCHeight.Tilt.Collect
