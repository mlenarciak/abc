module

public import PriceStability
public import OAI.NumberTheory.ABC.HeightPrice.Menu
public import OAI.NumberTheory.ABC.HeightPrice.Height
import all OAI.NumberTheory.ABC.HeightPrice.Menu
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Tactic.LinearCombination

/-!
For a fixed cold price, an archimedean exclusion at one power
is equivalent to a field-uniform version of placewise choice with
Euclidean size at infinity. The forward implication uses the gluing
and height lemmas of OpenAI/math, revision 0a7d702, Apache-2.0.
-/

noncomputable section
namespace ABCHeight.Stability

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K : Type} [Field K] [NumberField K]

@[expose] public def EuclideanMenu (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (s : Finset Plane),
    s.Nonempty → L.supp ⊆ s →
    ∀ (T : X → K), (∀ x, IsIntegral ℤ (T x)) →
    ∀ (B S p : ℝ), 0 ≤ B → 3 < S →
    ∀ (a b : Place K → ℝ), Gauge.HasMean a (-S) → Gauge.HasMean b B →
    (∀ v, Bound v T (b v)) →
    (∀ v, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T-Y) (a v)) →
    H.val L T ≤ ↑(p + (2*toll s+1)*(S+B)/(S-5/2))

variable {H : ColdPrice K}

public theorem euclidean_of_arch (h : ArchOnly H) : EuclideanMenu H := by
  intro X _ L s hs hL T hi B S p hB hS a b ha hb ht hy
  let θ := (S-5/2)/(S+B)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ' : θ ≤ 1 := (div_le_one (by linarith : 0 < S+B)).mpr (by linarith)
  refine gap_test h hs hL hi ht hy ⟨hθ,hθ'⟩ ?_ (blend_mean ha hb θ) ?_
  · have hh : S-5/2 ≠ 0 := by linarith
    have hh' : S+B ≠ 0 := by linarith
    have hh₀ : 2*S-5 ≠ 0 := by linarith
    unfold θ
    exact le_of_eq (by field_simp)
  · have hh : θ*(S+B)=S-5/2 := div_mul_cancel₀ _ (by linarith)
    linarith only [hh]

/-- At infinite places take the same approximation. At finite places
use 0, where integrality controls the residual. -/
public theorem stable_of_euclidean (h : EuclideanMenu H) : Stable H := by
  intro X _ L s hs hL T Z hT hi B S hB hS hb he hz
  have hn := H.val_eq_real L hT
  let d := (2*toll s+1)*(S+B)/(S-5/2)
  let p := H.real L T - (2*toll s+1)*(S+B)/(S-3)
  have hh : H.val L T ≤ ↑(p+d) := by
    refine h L s hs hL T hi B S p hB hS _ _ (Gauge.hasMean_arch _) (Gauge.hasMean_arch _) ?_ ?_
    · rintro (w|v)
      · rw [ga_inf]
        exact hb w
      · rw [ga_fin]
        intro x
        rw [exp_zero]
        exact (FinPlace.isIntegral_iff _).mp (hi x) v
    · rintro (w|v)
      · refine ⟨Z,hz,?_⟩
        rw [ga_inf]
        exact he w
      · refine ⟨0,by simp,?_⟩
        rw [sub_zero,ga_fin]
        intro x
        rw [exp_zero]
        exact (FinPlace.isIntegral_iff _).mp (hi x) v
  have hw := toll_nonneg H hs
  have hd : d < (2*toll s+1)*(S+B)/(S-3) :=
    div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  rw [hn,WithBot.coe_le_coe] at hh
  unfold p at hh
  linarith only [hh,hd]

public theorem single_iff_euclidean : Single H ↔ EuclideanMenu H :=
  ⟨euclidean_of_arch ∘ arch_of_single,single_of_stable ∘ stable_of_euclidean⟩

public theorem menu_of_single (h : Single H) : Menu H :=
  menu (arch_of_single h)

#print axioms single_iff_euclidean
end ABCHeight.Stability
