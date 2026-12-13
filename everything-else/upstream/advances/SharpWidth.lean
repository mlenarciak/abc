module

public import LogProduct
import all LogPrice
public import SharedProduct
import Mathlib.Tactic

/-! A logarithmic price cost is both sufficient and necessary. -/

public section
noncomputable section
namespace ABCHeight.Tilt.Sphere

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC.HeightPrice
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {P : ColdPrice K}

variable {I : Type} [Fintype I]

lemma shared_support (f : Option I → Plane) (E : Type) :
    (Layout.shared f E).supp ⊆ (↑(Finset.univ.image f) : Set Plane) :=
  (Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
    (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp)))

theorem on_sites_upper (hp : LogMenu P) (f : Option I → Plane) (ζ : ℝ) :
    OnSites P f ζ (Flat.width (Finset.univ.image f) * log (90/ζ)) := by
  intro N T h a hz hu hh hs ha hmean hT hY
  unfold LogMenu at hp
  have hc := hp (L := Layout.shared f (Fin (N+1))) (T := T) (p := 0)
    (Finset.univ_nonempty.image f) (shared_support f _)
    hz hu hh hs ha hmean hT (by simpa using hY)
  rwa [zero_add] at hc

theorem on_sites_floor {f : Option I → Plane} {ζ L : ℝ}
    (hP : OnSites P f ζ L) (hz : 0 < ζ) (hu : ζ ≤ 1) :
    Flat.width (Finset.univ.image f) * log (⌊20/(Fintype.card I*ζ)⌋₊+ (1:ℝ)) ≤ L := by
  apply on_sites_lower hP hz hu
  rw [mul_comm (Fintype.card I : ℝ), mul_assoc]
  rcases (show 0 ≤ (Fintype.card I:ℝ)*ζ by positivity).eq_or_lt with he | he
  · rw [← he,mul_zero]
    norm_num
  · exact (le_div_iff₀ he).mp (Nat.floor_le (by positivity))

/-- For every finite list of sites the leading coefficient is its width.
Repeated locations are permitted. The very same price has the original
product-formula comparison. -/
theorem sharp_width (K : Type) [Field K] [NumberField K] :
    ∃ P : ColdPrice K, LogMenu P ∧ P.ProductFormulaAt (.id K) ∧
      ∀ (I : Type) [Fintype I] (f : Option I → Plane) (ζ : ℝ), 0 < ζ → ζ ≤ 1 →
        OnSites P f ζ (Flat.width (Finset.univ.image f) * log (90/ζ)) ∧
        ∀ L : ℝ, OnSites P f ζ L →
          Flat.width (Finset.univ.image f) *
            log (⌊20/(Fintype.card I*ζ)⌋₊+ (1:ℝ)) ≤ L := by
  obtain ⟨P,hp,_,hf⟩ := logarithmic_price K
  exact ⟨P,hp,hf,fun I _ f ζ hz hu =>
    ⟨on_sites_upper hp f ζ, fun L h => on_sites_floor h hz hu⟩⟩

#print axioms sharp_width
end ABCHeight.Tilt.Sphere
