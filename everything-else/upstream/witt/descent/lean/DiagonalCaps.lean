import SummingOrders

/-!
# Clipping the parameter in successive diagonal estimates

The ordinary degree may fall by more than the degree in the amplitude.
This only helps because the multiplier `2*i+h` is nonnegative.
-/

noncomputable section

namespace ABCHeight.Descent

def cap (r h : ℝ) (i : ℕ) : ℝ := min 1 ((2*i+2+h)/(r+2))

variable {r h D : ℝ} {a : ℕ} {Z w S L M μ : ℕ → ℝ}

theorem cap_cost (hr : 0 < r+2) (i : ℕ) :
    (r+2)*cap r h i - 2 ≤ 2*i+h ∧
    (r+2)*(1-cap r h i) = max 0 (r-h-2*i) := by
  have sm : (r+2)*((2*(i:ℝ)+2+h)/(r+2)) = 2*i+2+h := by field_simp
  have he : (r+2)*cap r h i = min (r+2) (2*i+2+h) := by
    unfold cap
    rw [mul_min_of_nonneg _ _ hr.le, mul_one, sm]
  constructor
  · rw [he]
    linarith only [min_le_right (r+2) (2*(i:ℝ)+2+h)]
  rw [mul_sub, mul_one, he]
  rcases le_total (r+2) (2*(i:ℝ)+2+h) with hh | hh
  · rw [min_eq_left hh, max_eq_left (by linarith : r-h-2*i ≤ 0), sub_self]
  rw [min_eq_right hh, max_eq_right (by linarith : 0 ≤ r-h-2*i)]
  ring

theorem steps_of_caps (hr : 0 < r+2) (hh : 0 ≤ h)
    (start : S 0 = 0) (stop : M a = 0)
    (left : L a ≤ D - S a) (total : S a ≤ D)
    (weights : ∀ i < a, 0 ≤ w i ∧ w i ≤ 1) (growth : ∀ i < a, S i ≤ S (i+1))
    (hm : ∀ i < a, 0 ≤ μ i ∧ μ i ≤ M i - M (i+1))
    (diag : ∀ i < a,
      L i - L (i+1) + 2*M (i+1) ≤ Z i - w i * S i +
        ((r+2)*cap r h i-2)*μ i + (r+2)*(1-cap r h i)*(S (i+1)-S i)) :
    Steps r h D a Z w S L M := by
  refine ⟨start, stop, left, total, weights, growth, ?_⟩
  intro i hi
  have hc := cap_cost (h := h) hr i
  have hd := diag i hi
  rw [hc.2] at hd
  refine hd.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact mul_le_mul hc.1 (hm i hi).2 (hm i hi).1 (by positivity)

end ABCHeight.Descent
