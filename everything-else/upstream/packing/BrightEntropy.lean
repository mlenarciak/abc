import BrightComparison

/-!
# Entropy volumes and local code bounds

This transfer isolates the local code problem. A family of measurable
regions of volume at least exp(n(H−ε)) supporting at most exp(n(R+ε))
words at mutual Manhattan distance n gives packing base exp(1−H+R).
No boundary loss or Stirling remainder is needed.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

lemma power_factorial (n : ℕ) :
    (n : ℝ) ^ n ≤ exp (n : ℝ) * n.factorial := by
  have hf := Nat.factorial_pos n
  apply (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp
  have hs := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) (n+1)
  exact (Finset.single_le_sum (f := fun i : ℕ => (n : ℝ) ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans hs

def Region (N : ℕ) (H R : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
    ∃ S : Set (I → ℝ), MeasurableSet S ∧ exp (N * H) ≤ MeasureTheory.volume.real S ∧
      LocalCode S N (exp (N * R))

lemma Region.mono {N : ℕ} {H H' R R' : ℝ}
    (h : Region N H R) (hh : H' ≤ H) (hr : R ≤ R') : Region N H' R' := by
  intro I _ _ hI
  obtain ⟨S, hS, hvol, hc⟩ := h I hI
  refine ⟨S, hS, ?_, ?_⟩
  · exact (Real.exp_le_exp.mpr (by gcongr)).trans hvol
  intro J _ x hxs hsep
  exact (hc J x hxs hsep).trans (Real.exp_le_exp.mpr (by gcongr))

theorem Region.density {N : ℕ} {H R D : ℝ}
    (h : Region N H R) (hn : 0 < N)
    (hd : exp (1 - H + R) ≤ D) : DensityBound N D := by
  intro I _ _ hI A hA r hr hmin
  obtain ⟨S, hS, hvol, hc⟩ := h I hI
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hx := hc.scaled hS (exp_pos _).le hn' A hA hr hmin
  rw [hI] at hx
  have he : exp (N * R) * exp (N : ℝ) = exp (1 - H + R) ^ N * exp (N * H) := by
    rw [← Real.exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    ring
  apply le_of_mul_le_mul_right _ (exp_pos ((N : ℝ) * H))
  calc
    _ ≤ r ^ N * MeasureTheory.volume.real S := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ ≤ exp (N * R) * (N : ℝ) ^ N * |A.det| := hx
    _ ≤ exp (N * R) * (exp N * N.factorial) * |A.det| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (power_factorial N) (exp_pos _).le) (abs_nonneg _)
    _ = (exp (1 - H + R) ^ N * N.factorial * |A.det|) * exp (N * H) := by
      rw [← mul_assoc, he]
      ring
    _ ≤ _ := by gcongr

def EntropyInput (H R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Region n (H - ε) (R + ε)

theorem EntropyInput.density {H R D : ℝ} (h : EntropyInput H R)
    (hD : exp (1 - H + R) ≤ D) : DensityInput D := by
  intro a ha
  have he := log_pos ha
  filter_upwards [h (log a / 2) (by positivity), eventually_gt_atTop 0] with n hn hn'
  apply hn.density hn'
  rw [show 1 - (H - log a / 2) + (R + log a / 2) = 1 - H + R + log a by ring,
    exp_add, exp_log (by linarith : 0 < a)]
  exact mul_le_mul_of_nonneg_right hD (by linarith)

/-- Entropy h of the unscaled law and scales b below 1/C. -/
theorem entropy_rescale {h R C : ℝ} (hC : 0 < C)
    (hs : ∀ b : ℝ, 0 < b → b * C < 1 → EntropyInput (h + log b) R) :
    EntropyInput (h - log C) R := by
  intro ε hε
  let b := exp (-(ε / 2)) / C
  have hb : 0 < b := by unfold b; positivity
  have hbc : b * C < 1 := by
    rw [show b = _ from rfl, div_mul_cancel₀ _ hC.ne', Real.exp_lt_one_iff]
    linarith
  filter_upwards [hs b hb hbc (ε / 2) (by positivity)] with n hn
  apply hn.mono
  · unfold b
    rw [Real.log_div (by positivity) hC.ne', log_exp]
    linarith
  linarith

theorem entropy_packingBase {h R C : ℝ} (hC : 0 < C)
    (hs : ∀ b : ℝ, 0 < b → b * C < 1 → EntropyInput (h + log b) R)
    (gain : 0.05799 ≤ h - (2 - log 2) - log C - R) :
    DensityInput packingBase := by
  apply (entropy_rescale hC hs).density
  unfold packingBase
  rw [← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_add, exp_le_exp]
  linarith

end BrightABC
