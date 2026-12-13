module

public import PriceEuclidean
import all OAI.NumberTheory.ABC.HeightPrice.Menu
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace ABCHeight.Stability

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice


variable {K : Type} [Field K] [NumberField K] {H : ColdPrice K}

@[expose] public def Uniform (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (s : Finset Plane),
    s.Nonempty → L.supp ⊆ s →
    ∀ (T : X → K), T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (B δ : ℝ), 0 ≤ B → 0 < δ → (∀ w, archEu w T ≤ exp B) →
    let τ := 2*toll s+1
    let S := 4 + τ*B/δ
    ∀ n : ℕ, τ*S ≤ n*δ → ∀ Z,
      H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T-δ)) →
      ∃ w, exp (-S) < archEu w (tpow T n - Z)

omit [NumberField K] in
/-- A positive, n-independent lower bound on the archimedean error. -/
public theorem uniform_of_stable (h : Stable H) : Uniform H := by
  intro X _ L s hs hL T hT hi B δ hB hd hb
  let τ := 2*toll s+1
  let S := 4 + τ*B/δ
  have ht : 0 < τ := by have := toll_nonneg H hs; unfold τ; positivity
  have hS : 3 < S := by
    have hh : 0 ≤ τ*B/δ := by positivity
    unfold S
    linarith
  intro _ _ n hn Z hc
  change τ*S ≤ n*δ at hn
  by_contra! hsmall
  have hz : tpow T n ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
    exact Function.ne_iff.mpr ⟨fun _ => x, Finset.prod_ne_zero_iff.mpr (fun _ _ => hx)⟩
  have hi' : ∀ x, IsIntegral ℤ (tpow T n x) := fun x =>
    IsIntegral.prod _ (fun j _ => hi (x j))
  have hb' (w : InfinitePlace K) : archEu w (tpow T n) ≤ exp (n*B) := by
    rw [archEu_tpow,exp_nat_mul]
    exact pow_le_pow_left₀ (archEu_nonneg ..) (hb w) n
  apply h (L.pow n) s hs ((L.supp_pow n).trans hL) (tpow T n) Z hz hi' (n*B) S
    (by positivity) hS hb' hsmall
  have hp := fee_pow (H.val_eq_real L hT) n
  rw [H.val_eq_real _ hz,WithBot.coe_eq_coe] at hp
  refine hc.trans (WithBot.coe_le_coe.mpr ?_)
  rw [hp]
  have hw : τ*(S+n*B)/(S-3) ≤ n*δ := by
    rw [div_le_iff₀ (by linarith only [hS])]
    have hh : (S-4)*δ = τ*B := by rw [show S-4=τ*B/δ by unfold S; ring,div_mul_cancel₀ _ hd.ne']
    linarith only [hn,congrArg (fun x : ℝ => n*x) hh]
  change _ ≤ _ - τ*(S+n*B)/(S-3)
  linarith only [hw]

public theorem arch_of_uniform (h : Uniform H) : ArchOnly H := by
  intro X _ L T hT hi bad
  classical
  let s := insert (0:Plane) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hl : L.supp ⊆ s := fun x hx => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  obtain ⟨B,hB,hb⟩ := bound_inf T (fun _ => 0)
  have he (w) : archEu w T ≤ exp B := by
    have hh := hb w
    rw [zero_add] at hh
    exact hh
  let τ := 2*toll s+1
  let S := 4 + τ*B/1
  obtain ⟨n,hn⟩ := exists_nat_gt (max S (τ*S))
  obtain ⟨E,Z,h₁,h₂,h₃⟩ := bad n
  have h₄ : τ*S ≤ n*1 := by rw [mul_one]; exact (le_max_right ..).trans hn.le
  obtain ⟨w,hw⟩ := h L s hs hl T hT hi B 1 hB zero_lt_one he n h₄ Z h₃
  rw [h₁,add_sub_cancel_right] at hw
  exact hw.not_ge ((h₂ w).trans (exp_le_exp.mpr
    (neg_le_neg ((le_max_left S _).trans hn.le))))

public theorem arch_iff_uniform : ArchOnly H ↔ Uniform H :=
  ⟨uniform_of_stable ∘ stable_of_arch,arch_of_uniform⟩

#print axioms arch_iff_uniform
end ABCHeight.Stability
