import Polygon
import DegreeInduction

/-!
# From diagonal orders to the linear prefix inequality

All parameters are in the same normalization. The reduced polygon
charges the labels relative to the origin.
-/

noncomputable section

open Finset

namespace ABCHeight.Descent

variable {ι : Type*} {r h D f δ : ℝ} {a : ℕ} {Z w : ℕ → ℝ} {L M : ℝ}

/-- The order computation and unit interval bounds on the mixing weights. -/
structure Aggregate (r h D : ℝ) (a : ℕ) (Z w : ℕ → ℝ) (L M : ℝ) : Prop where
  weights : ∀ i < a, 0 ≤ w i ∧ w i ≤ 1
  sum : L ≤ h*M + running Z a + D * multiplier r h w a

theorem Steps.aggregate {S L' M' : ℕ → ℝ} (q : Steps r h D a Z w S L' M') :
    Aggregate r h D a Z w (L' 0) (M' 0) := ⟨q.weights, q.sum⟩

theorem multiplier_simple (q : Aggregate r h D a Z w L M)
    (ha : 1 ≤ a) (ht : (a:ℝ) ≤ r-h) :
    multiplier r h w a ≤ r - h + 1 - running w a := by
  have hw : running w a ≤ (a:ℝ) := by
    refine le_trans (b := ∑ _i ∈ range a, (1:ℝ))
      (sum_le_sum (fun j hj => (q.weights j (mem_range.mp hj)).2)) ?_
    simp
  have hw' : running w 1 ≤ 1 := by
    simpa [running] using (q.weights 0 ha).2
  exact max_le (by linarith only [hw, ht]) (by linarith only [hw'])

def linearCost (D f : ℝ) (s : Finset ι) (c u : ι → ℝ) : ℝ :=
  (1-f)*D + area s c u f

theorem Aggregate.grid_bound (q : Aggregate r h D a Z w L M)
    (ha : 1 ≤ a) (ht : (a:ℝ) ≤ r-h) (hr : 0 < r+2)
    (hd : 0 ≤ D) (hh : (r+2)*f - 1 - δ ≤ h) (hδ : δ = 0 ∨ δ = 1)
    {s : Finset ι} {c u : ι → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j)
    (hz : ∀ i < a, Z i - D*w i ≤ polygon s c u (grid (r+2) f δ i)) :
    L ≤ h*M + (r+2) * linearCost D f s c u + δ * (D + polygon s c u f) := by
  have hs : running Z a - D * running w a ≤
      (r+2) * area s c u f + δ * polygon s c u f := by
    refine le_trans ?_ (polygon_sum hr hδ hc u f a)
    unfold running
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum (fun i hi => hz i (mem_range.mp hi))
  have hm := mul_le_mul_of_nonneg_left (multiplier_simple q ha ht) hd
  unfold linearCost
  linarith only [q.sum, hs, hm, mul_le_mul_of_nonneg_left hh hd]

end ABCHeight.Descent
