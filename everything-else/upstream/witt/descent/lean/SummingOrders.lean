import PrefixBounds

/-!
# Summing the successive losses in the diagonal estimate

The index starts at zero. At each step `S` records the accumulated
order on the diagonal, `L` is the residual weight and `M` the residual
ordinary degree. Keeping the signed term in `S` is important.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent

def running (w : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, w j

def multiplier (r h : ℝ) (w : ℕ → ℝ) (a : ℕ) :=
  max 1 (r-h-(running w a - running w 1))

variable {r h : ℝ} {a i : ℕ} {w : ℕ → ℝ}

theorem running_inc (w : ℕ → ℝ) (i : ℕ) : running w (i+1) = running w i + w i :=
  sum_range_succ _ _

theorem running_below (hw : ∀ j < a, 0 ≤ w j) (hi : i ≤ a) :
    running w i ≤ running w a :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j hj _ => hw j (mem_range.mp hj))

theorem running_above (hw : ∀ j < a, w j ≤ 1) (hi : i < a) :
    running w (i+1) ≤ running w 1 + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [running_inc _ (i+1), Nat.cast_succ]
    linarith only [ih (by omega), hw (i+1) hi]

theorem multiplier_bound (r h : ℝ)
    (hw : ∀ j < a, 0 ≤ w j ∧ w j ≤ 1) (hi : i < a) :
    max 0 (r-h-2*i) ≤ multiplier r h w a + running w a - running w (i+1) := by
  have hh : (1:ℝ) ≤ multiplier r h w a := le_max_left _ _
  have hq : r-h-(running w a - running w 1) ≤ multiplier r h w a := le_max_right _ _
  apply max_le
  · linarith only [hh, running_below (fun j hj => (hw j hj).1) (show i+1 ≤ a by omega)]
  · linarith only [hq, running_above (fun j hj => (hw j hj).2) hi,
      Nat.cast_nonneg (α := ℝ) i]

/-- Abstract form of a sequence of highest amplitude extractions.
`Z i` is the weighted mean of the costs at the chosen cap.
`w i` is the fraction which comes from that mean. -/
structure Steps (r h D : ℝ) (a : ℕ) (Z w S L M : ℕ → ℝ) : Prop where
  start : S 0 = 0
  stop : M a = 0
  left : L a ≤ D - S a
  total : S a ≤ D
  weights : ∀ i < a, 0 ≤ w i ∧ w i ≤ 1
  growth : ∀ i < a, S i ≤ S (i+1)
  diagonal : ∀ i < a,
    L i - L (i+1) + 2*M (i+1) ≤ Z i - w i * S i +
      (2*i+h)*(M i - M (i+1)) + max 0 (r-h-2*i)*(S (i+1)-S i)

variable {D : ℝ} {Z S L M : ℕ → ℝ}

theorem Steps.sum (q : Steps r h D a Z w S L M) :
    L 0 ≤ h*M 0 + running Z a + D * multiplier r h w a := by
  let c := multiplier r h w a
  let v (i : ℕ) := L i - (2*i+h)*M i + (c + running w a - running w i)*S i
  have step : ∀ i < a, v i - v (i+1) ≤ Z i := by
    intro i hi
    have hc := multiplier_bound r h q.weights hi
    have he := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (q.growth i hi))
    unfold v c
    rw [running_inc _ i, Nat.cast_succ]
    rw [running_inc _ i] at he
    linarith only [q.diagonal i hi, he]
  have hs : v 0 - v a ≤ running Z a := by
    rw [← sum_range_sub' v a]
    exact sum_le_sum (fun j hj => step j (mem_range.mp hj))
  have hc : 1 ≤ c := le_max_left _ _
  have hx := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr q.total)
  unfold v at hs
  rw [q.start, q.stop, Nat.cast_zero] at hs
  change L 0 ≤ h*M 0 + running Z a + D*c
  linarith only [q.left, hs, hx]

end ABCHeight.Descent
