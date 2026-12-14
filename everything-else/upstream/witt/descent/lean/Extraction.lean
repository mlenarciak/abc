import GridBound

/-!
# Reassembling the cost of a Hasse coefficient

Choose all exponents of the leading tuple in the slots up to the
cutoff. Here `α i` is the exponent of slot `i+1` in normalized units.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent

def removed (h : ℝ) (α : ℕ → ℝ) (r : ℕ) :=
  ∑ i ∈ range r, if (i:ℝ)+1 ≤ h then ((i:ℝ)+1)*α i else 0

def remainingDeg (h : ℝ) (α : ℕ → ℝ) (r : ℕ) :=
  ∑ i ∈ range r, if (i:ℝ)+1 ≤ h then 0 else α i

theorem debit_identity {W α : ℕ → ℝ} {r : ℕ} (h : ℝ)
    (hp : ∀ i < r, W (i+1) - W i = ((i:ℝ)+1)*α i) :
    debit h W r = removed h α r + h * remainingDeg h α r := by
  unfold debit removed remainingDeg
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hp i (mem_range.mp hi), ratio]
  have hx : (0:ℝ) < i+1 := by positivity
  rcases le_or_gt ((i:ℝ)+1) h with hq | hq
  · rw [min_eq_left ((one_le_div hx).mpr hq), ite_eq_left hq, ite_eq_left hq]
    ring
  rw [min_eq_right ((div_le_one hx).mpr hq.le), ite_eq_right hq.not_ge, ite_eq_right hq.not_ge]
  field_simp
  ring

variable {ι : Type*} {r a : ℕ} {h D f δ Ω B A X : ℝ} {Z w W α : ℕ → ℝ} {L M : ℝ}

/-- The degree estimate after extraction of the initial slots, with all
losses measured in the same units. The parameter `M` records the ordinary
degree of the Hasse coefficient. -/
theorem prefix_charge (q : Aggregate r h D a Z w L M)
    (ha : 1 ≤ a) (ht : (a:ℝ) ≤ r-h) (hd : 0 ≤ D)
    (hh : h = (r+2)*f - 1 - δ) (hp : 0 ≤ h) (hδ : δ = 0 ∨ δ = 1)
    {s : Finset ι} {c u : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (hz : ∀ i < a, Z i - D*w i ≤ polygon s c u (grid (r+2) f δ i))
    (hl : linearCost D f s c u ≤ A)
    (hb : 2*A + δ * (D + polygon s c u f) ≤ B)
    (hw : ∀ i < r, W (i+1) - W i = ((i:ℝ)+1)*α i)
    (hv : X ≤ L + removed h α r)
    (hm : M ≤ Ω + remainingDeg h α r) :
    X ≤ A*r + B + h*Ω + debit h W r := by
  have hr : (0:ℝ) < r+2 := by positivity
  have hg := q.grid_bound ha ht hr hd hh.symm.le hδ hc hz
  rw [debit_identity h hw]
  linarith only [hg, hv, hb, mul_le_mul_of_nonneg_left hm hp, mul_le_mul_of_nonneg_left hl hr.le]

end ABCHeight.Descent
