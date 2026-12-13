module

public import ForkRotate
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import Mathlib.Tactic.LinearCombination

/-! Any three distinct planar sites obstruct menu prices based on ranks alone. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Cuts

open Real NumberField OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {P : Rule K} {C : ℝ}

/-- The two cheapest wires have length strictly below the shared-label
width, even for collinear sites. -/
lemma two_cheaper {a b c : Plane} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    max (dist b c) (dist c a) < Flat.width {a,b,c} ∨
    max (dist c a) (dist a b) < Flat.width {a,b,c} ∨
    max (dist a b) (dist b c) < Flat.width {a,b,c} := by
  rw [Flat.Cap.width_triangle,perim3]
  have h₁ := dist_pos.mpr hab
  have h₂ := dist_pos.mpr hbc
  have h₃ := dist_pos.mpr hca
  simp only [max_lt_iff]
  by_cases h : dist a b < (dist a b + dist b c + dist c a)/2
  · by_cases h' : dist b c < (dist a b + dist b c + dist c a)/2
    · exact .inr (.inr ⟨h,h'⟩)
    · exact .inr (.inl ⟨by linarith,h⟩)
  · left; constructor <;> linarith

theorem no_plane_menu_bounded {a b c : Plane} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) {D : ℝ} (hd : 0 ≤ D) (hP : RankOnly P)
    (h₀ : ∀ n [NeZero n], P n 0 ≤ 0)
    (hl : ∀ n [NeZero n], P n (fork 1 0) ≤ ↑(dist b c*log n+D))
    (hr : ∀ n [NeZero n], P n (fork 0 1) ≤ ↑(dist c a*log n+D))
    (ht : ∀ n [NeZero n], P n third ≤ ↑(dist a b*log n+D))
    (hg : ∀ n [NeZero n], ↑(Flat.width {a,b,c}*log n-D) ≤ P n ghz) :
    ¬ CubeMenu P C :=
  no_three_wire_menu hP dist_nonneg dist_nonneg dist_nonneg hd
    (two_cheaper hab hbc hca) h₀ hl hr ht hg

theorem no_plane_menu {a b c : Plane} (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (hP : RankOnly P)
    (h₀ : ∀ n [NeZero n], P n 0 ≤ 0)
    (hl : ∀ n [NeZero n], P n (fork 1 0) = ↑(dist b c*log n))
    (hr : ∀ n [NeZero n], P n (fork 0 1) = ↑(dist c a*log n))
    (ht : ∀ n [NeZero n], P n third = ↑(dist a b*log n))
    (hg : ∀ n [NeZero n], P n ghz = ↑(Flat.width {a,b,c}*log n)) :
    ¬ CubeMenu P C := by
  refine no_plane_menu_bounded hab hbc hca le_rfl hP h₀ ?_ ?_ ?_ ?_ <;> intro i _
  · rw [hl,add_zero]
  · rw [hr,add_zero]
  · rw [ht,add_zero]
  · rw [hg,sub_zero]

#print axioms no_plane_menu
end ABCHeight.Cuts
