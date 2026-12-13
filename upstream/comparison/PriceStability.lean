module

public import OAI.NumberTheory.ABC.HeightPrice.Offers
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import Mathlib.Tactic.LinearCombination

/-!
The archimedean obstruction in the proof of Menu is equivalent
to one explicit tensor exponent per integral target. It is also
equivalent to a single-step stability bound. The proof uses the
upstream two-term expansion but no adelic price theorem.
-/

noncomputable section
namespace ABCHeight.Stability

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] [NumberField K] [Finite X]

@[expose] public section

/-- A dimension-free stability bound for one archimedean approximation. -/
def Stable (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (s : Finset Plane),
    s.Nonempty → L.supp ⊆ s →
    ∀ (T Z : X → K), T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (B S : ℝ), 0 ≤ B → 3 < S →
    (∀ w, archEu w T ≤ exp B) → (∀ w, archEu w (T-Z) ≤ exp (-S)) →
    ¬ H.val L Z ≤ ↑(H.real L T - (2*toll s+1)*(S+B)/(S-3))

/-- The selected exponent uses no values of the unknown price. -/
def exponent (s : Finset Plane) (B : ℝ) :=
  ⌈3+(2*toll s+1)*(1+B)⌉₊

/-- A single-distance exclusion at a prescribed power of each target. -/
def Single (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (s : Finset Plane),
    s.Nonempty → L.supp ⊆ s →
    ∀ (T : X → K), T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (B : ℝ), 0 ≤ B → (∀ w, archEu w T ≤ exp B) →
    let n := exponent s B
    ¬ ∃ E Z, tpow T n = E + Z ∧ (∀ w, archEu w E ≤ exp (-(n:ℝ))) ∧
      H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T-1))

end

variable {H : ColdPrice K}

public theorem stable_of_arch (h : ArchOnly H) : Stable H := by
  intro X _ L s hs hL T Z hT hi B S hB hS hb he hz
  let θ := (S-3)/(S+B)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ' : θ ≤ 1 := (div_le_one (by linarith : 0 < S+B)).mpr (by linarith)
  have hgap : 2*toll s+1 ≤ θ*((2*toll s+1)*(S+B)/(S-3)) := by
    have hh : S-3 ≠ 0 := by linarith
    have hh' : S+B ≠ 0 := by linarith
    unfold θ
    exact le_of_eq (by field_simp)
  have hb' (w : InfinitePlace K) : blend (.inf w) θ (-S) B = -1 := by
    rw [blend,ga_inf]
    have hh : θ*(S+B)=S-3 := div_mul_cancel₀ _ (by linarith)
    linarith only [hh]
  apply h L hT hi
  intro n
  let U := cut T Z n θ
  refine ⟨tpow T n-U,U,(sub_add_cancel ..).symm,?_,?_⟩
  · intro w
    have hh := cut_bound (show Bound (.inf w) (T-Z) (-S) from he w)
      (show Bound (.inf w) T B from hb w) (by linarith) hθ' n
    rw [hb',mul_neg_one] at hh
    exact hh
  · rw [mul_sub,mul_one]
    exact cut_fee hs hL (H.val_eq_real _ hT).le hz hθ hgap n

omit [NumberField K] in
public theorem single_of_stable (h : Stable H) : Single H := by
  intro X _ L s hs hL T hT hi B hB hb
  let n := exponent s B
  have hn : 3+(2*toll s+1)*(1+B) ≤ (n:ℝ) := Nat.le_ceil _
  have hn₀ : 3 < (n:ℝ) := by
    have := toll_nonneg H hs
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hn
  have hp := fee_pow (H.val_eq_real L hT) n
  have hz : tpow T n ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hT
    exact Function.ne_iff.mpr ⟨fun _ => x, Finset.prod_ne_zero_iff.mpr (fun _ _ => hx)⟩
  have hi' : ∀ x, IsIntegral ℤ (tpow T n x) := fun x =>
    IsIntegral.prod _ (fun j _ => hi (x j))
  have hb' (w : InfinitePlace K) : archEu w (tpow T n) ≤ exp (n*B) := by
    rw [archEu_tpow,exp_nat_mul]
    exact pow_le_pow_left₀ (archEu_nonneg ..) (hb w) n
  change ¬ ∃ E Z, tpow T n = E + Z ∧ (∀ w, archEu w E ≤ exp (-(n:ℝ))) ∧
      H.val (L.pow n) Z ≤ ↑((n:ℝ)*(H.real L T-1))
  rintro ⟨E,Z,he,he',hc⟩
  apply h (L.pow n) s hs ((L.supp_pow n).trans hL) (tpow T n) Z hz hi' (n*B) n
    (by positivity) (by linarith only [hn₀]) hb' (fun w => by rw [he,add_sub_cancel_right]; exact he' w)
  rw [H.val_eq_real _ hz,WithBot.coe_eq_coe] at hp
  refine hc.trans (WithBot.coe_le_coe.mpr ?_)
  rw [hp]
  have hw : (2*toll s+1)*(n+n*B)/(n-3:ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith only [hn₀])]
    linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n)]
  linarith only [hw]

public theorem arch_of_single (h : Single H) : ArchOnly H := by
  intro X _ L T hT hi bad
  classical
  let s := insert (0:Plane) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨B,hB,hb⟩ := bound_inf T (fun _ => 0)
  have hl : L.supp ⊆ s := fun x hx => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  apply h L s hs hl T hT hi B hB (fun w => ?_) (bad _)
  have he := hb w
  rw [zero_add] at he
  exact he

public theorem arch_iff_stable : ArchOnly H ↔ Stable H :=
  ⟨stable_of_arch,arch_of_single ∘ single_of_stable⟩

public theorem arch_iff_single : ArchOnly H ↔ Single H :=
  ⟨single_of_stable ∘ stable_of_arch,arch_of_single⟩

#print axioms arch_iff_single
end ABCHeight.Stability
