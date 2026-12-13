import ResonanceTransfer

/-!
Project one full period before obtaining a short resonance.
The lower bound may sum over a small cluster of frequencies.
This permits arbitrarily many additional coordinates of tiny size.
-/

namespace ProjectedResonance
open Finset

lemma full_period (N : ℕ) (k : ℤ) (x : ℝ) (hN : 0 < N) (hk : |k| < N) :
    (∑ t ∈ range N, Real.cos (x + (t:ℝ)*(2*Real.pi*(k:ℝ)/N))) =
      if k = 0 then (N:ℝ)*Real.cos x else 0 := by
  by_cases h : k = 0
  · simp [h]
  rw [if_neg h]
  let a := Real.pi*(k:ℝ)/N
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hb : -(N:ℝ) < k ∧ (k:ℝ) < N := by
    exact_mod_cast (abs_lt.mp hk)
  have he : Real.sin a ≠ 0 := by
    rcases lt_or_gt_of_ne h with hneg|hpos
    · have hlt : 0 < -a := by
        unfold a
        rw [← neg_div,← mul_neg]
        exact div_pos (mul_pos Real.pi_pos (by exact_mod_cast neg_pos.mpr hneg)) hn
      have hlt' : -a < Real.pi := by
        unfold a
        rw [← neg_div, div_lt_iff₀ hn]
        linarith [mul_lt_mul_of_pos_left hb.1 Real.pi_pos]
      have hsin := Real.sin_pos_of_pos_of_lt_pi hlt hlt'
      rw [Real.sin_neg] at hsin
      linarith
    have hlt : 0 < a :=
      div_pos (mul_pos Real.pi_pos (by exact_mod_cast hpos)) hn
    have hlt' : a < Real.pi := by
      unfold a
      rw [div_lt_iff₀ hn]
      exact mul_lt_mul_of_pos_left hb.2 Real.pi_pos
    exact (Real.sin_pos_of_pos_of_lt_pi hlt hlt').ne'
  have h2 : (2:ℝ)*Real.pi*(k:ℝ)/N = 2*a := by unfold a; ring
  rw [h2]
  let g (t : ℕ) := Real.sin (x+(t:ℝ)*(2*a)-a)
  apply (mul_left_cancel₀ (show 2 * Real.sin a ≠ 0 from mul_ne_zero (by norm_num) he))
  rw [mul_zero,mul_sum]
  calc
    _ = ∑ t ∈ range N, (g (t+1) - g t) := by
      apply sum_congr rfl
      intro t _
      unfold g
      push_cast
      rw [show x+((t:ℝ)+1)*(2*a)-a=x+(t:ℝ)*(2*a)+a by ring,
        Real.sin_add (x+(t:ℝ)*(2*a)) a, Real.sin_sub (x+(t:ℝ)*(2*a)) a]
      ring
    _ = 0 := by
      rw [sum_range_sub]
      unfold g
      have hh : x+(N:ℝ)*(2*a)-a = x-a+(k:ℝ)*(2*Real.pi) := by
        unfold a
        field_simp
        ring
      rw [hh, Real.sin_add_int_mul_two_pi]
      simp

variable {ι κ J : Type*}

lemma projected_sum (N : ℕ) (H : Finset ι) (w x : ι → ℝ) (k : ι → ℤ)
    (hN : 0 < N) (hk : ∀ i ∈ H, |k i| < N) :
    (∑ t ∈ range N, ∑ i ∈ H,
      w i * Real.cos (x i + (t:ℝ)*(2*Real.pi*(k i:ℝ)/N))) =
      (N:ℝ) * ∑ i ∈ H with k i = 0, w i * Real.cos (x i) := by
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,full_period N _ _ hN (hk i hi)]
  split <;> ring


/-- Pointwise comparison along the full period bounds the mass of
all frequencies on the exact hyperplane. -/
theorem mass_comparison (N : ℕ) (H : Finset ι) (G : Finset κ)
    (w : ι → ℝ) (v : κ → ℝ) (k : ι → ℤ) (l : κ → ℤ)
    (hN : 0 < N) (hk : ∀ i ∈ H, |k i| < N) (hl : ∀ i ∈ G, |l i| < N)
    (hc : ∀ t ∈ range N,
      (∑ i ∈ H, w i * Real.cos ((t:ℝ)*(2*Real.pi*(k i:ℝ)/N))) ≤
      (∑ i ∈ G, v i * Real.cos ((t:ℝ)*(2*Real.pi*(l i:ℝ)/N)))) :
    (∑ i ∈ H with k i = 0, w i) ≤ (∑ i ∈ G with l i = 0, v i) := by
  have he := projected_sum N H w (fun _ => 0) k hN hk
  have hg := projected_sum N G v (fun _ => 0) l hN hl
  simp only [zero_add, Real.cos_zero, mul_one] at he hg
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
  rw [← he, ← hg]
  exact sum_le_sum hc

open ResonanceTransfer

/-- An average that is nonpositive on every difference yields a negative
phase even when the lower bound is spread over many central frequencies.
H is the whole exact hyperplane, G the subset satisfying the approximate
cutoff, C the cluster with nearly constant phases. -/
theorem cluster_transfer (s : Finset J) (C G H : Finset ι) [DecidableEq ι]
    (w f : ι → ℝ) (θ : ι → J → ℝ) (δ : ℝ)
    (sub : G ⊆ H) (sub' : C ⊆ G) (hp : 0 < s.card)
    (hw : ∀ h ∈ H, 0 ≤ w h) (hd : 0 ≤ δ)
    (cut : ∀ i ∈ s, ∀ j ∈ s, ∑ h ∈ H,
        w h * Real.cos (f h + (θ h i - θ h j)) ≤ 0)
    (core : ∀ h ∈ C, (s.card:ℝ)^2 / 4 ≤ Real.cos (f h) * power s (θ h))
    (tail : ∀ h ∈ H \ G, power s (θ h) ≤ δ * (s.card:ℝ)^2)
    (gap : δ * (∑ h ∈ H, w h) < (∑ h ∈ C, w h) / 4) :
    ∃ h ∈ G, Real.cos (f h) < 0 := by

  by_contra! h
  let F : ι → ℝ := fun a => w a * Real.cos (f a) * power s (θ a)
  have he : ∑ a ∈ H, F a ≤ 0 := by
    unfold F
    rw [← average]
    exact sum_nonpos fun i hi => sum_nonpos (cut i hi)
  have pos : ∀ a ∈ G, 0 ≤ F a := by
    intro a ha
    exact mul_nonneg (mul_nonneg (hw a (sub ha)) (h a ha)) (power_nonneg s _)
  have low : (∑ a ∈ C, w a) * ((s.card:ℝ)^2/4) ≤ ∑ a ∈ G, F a := by
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub' fun a ha _ => pos a ha)
    apply sum_le_sum
    intro a ha
    unfold F
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (core a ha) (hw a (sub (sub' ha)))
  have upper : (∑ a ∈ H \ G, -F a) ≤ (∑ a ∈ H, w a) * (δ * (s.card:ℝ)^2) := by
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (@sdiff_subset _ _ H G)
      fun a ha _ => mul_nonneg (hw a ha) (by positivity))
    apply sum_le_sum
    intro a ha
    have hx := hw a (mem_sdiff.mp ha).1
    have hy := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (f a)) hx)
      (power_nonneg s (θ a))
    have hz := mul_le_mul_of_nonneg_left (tail a ha) hx
    unfold F
    linarith
  rw [sum_neg_distrib] at upper
  have hz := mul_lt_mul_of_pos_right gap (show (0:ℝ) < (s.card:ℝ)^2 by positivity)
  have ht := sum_sdiff sub (f:=F)
  linarith

end ProjectedResonance

#print axioms ProjectedResonance.mass_comparison
#print axioms ProjectedResonance.cluster_transfer
