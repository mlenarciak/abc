import RankSchedule

/-!
# Normalizing an extracted coefficient and its prefix

The coefficient exponents are ordinary integers before rescaling.
The same normalization is applied to their prefix sums.
-/

noncomputable section

open Finset
open ABCHeight.Descent.Tangent

namespace ABCHeight.Descent.Check

def divide (x : ℕ → ℝ) (τ : ℝ) (i : ℕ) := x i / τ

theorem removed_scale (α : ℕ → ℝ) (τ h : ℝ) (r : ℕ) :
    removed h (divide α τ) r = removed h α r / τ := by
  unfold removed
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  unfold divide
  rw [← div_eq_mul_inv]
  split
  · rw [mul_div_assoc]
  · rw [zero_div]

theorem remaining_scale (α : ℕ → ℝ) (τ h : ℝ) (r : ℕ) :
    remainingDeg h (divide α τ) r = remainingDeg h α r / τ := by
  unfold remainingDeg
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  unfold divide
  rw [← div_eq_mul_inv]
  split
  · rw [zero_div]
  · rfl

variable {F : Type} [Field F] {v : Profile} {k N base r : ℕ} {f δ D B Ω : ℝ}
    {s : Finset F} {costs : F → ℝ} {ℓ : ℕ → F} {τ X L : ℝ} {P : ZP ℕ F}
    {W α : ℕ → ℝ}

theorem Plan.payment (p : Plan v k N base f δ D B Ω) (hr : base < r)
    (hl : Labels v k N τ s costs ℓ) (hp : Admissible s costs r L P)
    (hw : ∀ i < r, W (i+1) - W i = ((i:ℝ)+1)*α i)
    (hv : τ*X ≤ L + removed (shift base f r) α r)
    (hm : (Tangent.mass P:ℝ) ≤ costs 0/4 + remainingDeg (shift base f r) α r) :
    X ≤ D*r + B + shift base f r * Ω + debit (shift base f r) (divide W τ) r := by
  obtain ⟨hh, _, h2, ht, hc, he⟩ := p.shift_data hr
  have ha := aggregate_of_polynomial hl hp hh.le hc
  refine prefix_charge (α := divide α τ) ha (by omega) ht (by positivity) he hh.le p.mode
    (s := range (k+1)) (c := charge v) (u := node)
    (fun i _ => charge_nonneg _ _) (fun i _ => (bill_grid he i).le) p.costs.1
    p.costs.2 ?_ ?_ ?_
  · intro i hi
    unfold divide
    rw [← sub_div, hw i hi, mul_div_assoc]
  · rw [removed_scale, ← add_div, le_div_iff₀ hl.scale, mul_comm]
    exact hv
  · rw [remaining_scale, div_le_iff₀ hl.scale]
    rw [hl.origin.2] at hm
    rw [add_mul, div_mul_cancel₀ _ hl.scale.ne']
    linarith only [hm, mul_le_mul_of_nonneg_left p.origin hl.scale.le]

end ABCHeight.Descent.Check
