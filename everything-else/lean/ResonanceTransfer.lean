import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
A finite Fourier transference lemma for the shifted simultaneous
approximation argument. Frequencies are arbitrary finite labels. A
sample and its independent copy implement the triangular averaging.
The cosine-only formulation makes the nonnegative Fourier factors
explicit and works for any finite sampling set.
-/

namespace ResonanceTransfer

open Finset

variable {ι J : Type*}

noncomputable def power (s : Finset J) (θ : J → ℝ) : ℝ :=
  (∑ j ∈ s, Real.cos (θ j)) ^ 2 + (∑ j ∈ s, Real.sin (θ j)) ^ 2

lemma power_nonneg (s : Finset J) (θ : J → ℝ) :
    0 ≤ power s θ :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma power_const (s : Finset J) (θ : J → ℝ) (hz : ∀ j ∈ s, θ j = 0) :
    power s θ = (s.card:ℝ)^2 := by
  have hc : ∑ j ∈ s, Real.cos (θ j) = (s.card:ℝ) := by
    calc
      _ = ∑ _j ∈ s, (1:ℝ) := sum_congr rfl fun j hj => by simp [hz j hj]
      _ = _ := by simp
  have hs : ∑ j ∈ s, Real.sin (θ j) = 0 :=
    sum_eq_zero fun j hj => by simp [hz j hj]
  simp [power,hc,hs]

lemma cosine_identity (s : Finset J) (θ : J → ℝ) (x : ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, Real.cos (x+(θ i-θ j)) =
      Real.cos x * power s θ := by
  simp only [Real.cos_add, Real.cos_sub, Real.sin_sub, mul_add, mul_sub,
    ← mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  unfold power
  ring
lemma average (s : Finset J) (H : Finset ι) (w f : ι → ℝ)
    (θ : ι → J → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, ∑ h ∈ H,
        w h * Real.cos (f h + (θ h i - θ h j)) =
      ∑ h ∈ H, w h * Real.cos (f h) * power s (θ h) := by
  calc
    _ = ∑ i ∈ s, ∑ h ∈ H, ∑ j ∈ s,
        w h * Real.cos (f h + (θ h i - θ h j)) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      simp only [← mul_sum, cosine_identity,mul_assoc]

/-- A nonzero frequency with negative cosine in a specified set.
G is the set obeying the desired simultaneous resonance cutoffs.
The tail bound may be obtained from univariate geometric sums. -/
theorem finite_transfer (s : Finset J) (G H : Finset ι) [DecidableEq ι]
    (w f : ι → ℝ) (θ : ι → J → ℝ) (δ : ℝ)
    (sub : G ⊆ H) (zero : ι) (hz : zero ∈ G)
    (hζ : f zero = 0) (hθ : ∀ i ∈ s, θ zero i = 0)
    (hw : ∀ h ∈ H, 0 ≤ w h)
    (cut : ∀ i ∈ s, ∀ j ∈ s, ∑ h ∈ H,
        w h * Real.cos (f h + (θ h i - θ h j)) ≤ δ)
    (tail : δ * (s.card:ℝ)^2 + ∑ h ∈ H \ G, w h * power s (θ h)
        < w zero * (s.card:ℝ)^2) :
    ∃ h ∈ G, h ≠ zero ∧ Real.cos (f h) < 0 := by
  by_contra! h
  let F : ι → ℝ := fun a => w a * Real.cos (f a) * power s (θ a)
  have upper : ∑ a ∈ H, F a ≤ δ * (s.card:ℝ)^2 := by
    unfold F
    rw [← average]
    refine le_trans (sum_le_sum (s:=s) (g:=fun _ => ∑ _j ∈ s, δ)
      fun i hi => sum_le_sum (cut i hi)) ?_
    simp only [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have pos : ∀ a ∈ G, 0 ≤ F a := by
    intro a ha
    have hc : 0 ≤ Real.cos (f a) := by
      by_cases h0 : a = zero
      · simp [h0,hζ]
      exact h a ha h0
    exact mul_nonneg (mul_nonneg (hw a (sub ha)) hc) (power_nonneg s _)
  have low : w zero * (s.card:ℝ)^2 ≤ ∑ a ∈ G, F a := by
    have he : F zero = w zero * (s.card:ℝ)^2 := by
      simp [F, hζ, power_const s _ hθ]
    rw [← he]
    exact single_le_sum pos hz
  have neg : -(∑ a ∈ H \ G, w a * power s (θ a)) ≤ ∑ a ∈ H \ G, F a := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro a ha
    have hx := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (f a))
      (hw a (mem_sdiff.mp ha).1)
    simpa [F] using mul_le_mul_of_nonneg_right hx (power_nonneg s (θ a))
  have he := sum_sdiff sub (f:=F)
  linarith

end ResonanceTransfer

#print axioms ResonanceTransfer.finite_transfer
