import ABCHeight.Descent.Link
import WeightedLabels

/-!
# Weighted diagonal estimate at the actual peak coefficient

The external WeightedLabels module supplies the ordinary root budget.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

variable {F σ : Type*} [Field F] [DecidableEq F]

/-- The diagonal inequality. Signed filtration and root multiplicity
apply directly to the peak after replacing z by B+t. -/
theorem weighted_peak (w : σ → ℕ) {P : ZP σ F}
    (s : Finset F) (W D : F → ℝ) {a p M S : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hz : 0 ∈ s) (h0 : W 0 = p)
    (hw : ∀ c ∈ s, 0 ≤ W c ∧ W c ≤ p) (hm : ∑ c ∈ s, W c = 1)
    (hr : ∀ c ∈ s, InRange w a (translate w c P))
    (ht : ∀ c ∈ s, Tag M (D c - S) (translate w c P))
    {d : σ →₀ ℕ} {b j : ℕ}
    (hn : (d.optionElim b).optionElim j ∈ (atNode (peak w (pack P))).support) :
    (b : ℝ) ≤ (∑ c ∈ s, W c * D c) - (S + 2*(M-d.degree)) +
      (a*(1-p)-1)*j + a*p*width w P := by
  refine weighted_diagonal (ray w P d b j) s W D ha hp hz h0 hw hm ?_ ?_
  · exact_mod_cast ray_width w P d b j
  intro c hc
  exact ray_order_bound w c ha (hr c hc) (ht c hc) (ray_nonzero w hn)

end ABCHeight.Descent.Tangent
