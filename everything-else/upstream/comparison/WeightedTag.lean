module

/- Joining scalar spectral duality and the diagonal support calculation.
The input inequalities refer to the logarithms of two triangle labels.
The paper derives them from the two-cut bound and spectral geometry. -/

public import CutArc
public import CutSpectrum
import Mathlib.Tactic.LinearCombination

namespace ABCHeight.CutDual

open CutArc

@[expose] public section

/-- Scalar consequences of the wire triangle inequalities and the
two CAT(0) midpoint inequalities, using the midpoint of AM. -/
theorem midpoint_cap {α p q μ ν : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hq'' : q ≤ μ+ν)
    (hl : 4*μ^2 + p^2 ≤ 2*(α^2 + (1-α)^2))
    (ht : 4*ν^2 + p^2 ≤ 2*(α^2 + (1-α)^2)) :
    Cap (2*α-1) p q := by
  refine ⟨hp,hp',hq,hq',?_⟩
  have hh := pow_le_pow_left₀ hq hq'' 2
  nlinarith only [hh,hl,ht,sq_nonneg (μ-ν)]

/-- The diagonal AMT label of log size x, together with a diagonal
LMT label of log size y, has no excess over the test wire once
(2α−1)y ≥ x. The lower bound is the explicit matrix witness. -/
theorem long_mask {S Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {A : Family S Ω} {T : S} {k x y α : ℝ}
    (hc : A.Comparison T k)
    (hl : ∀ i t, A.Allowed i t → t*A.f T i ≤ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ α) (hsize : x ≤ (2*α-1)*y)
    (htri : ∀ i t, A.Allowed i t → ∃ p q u v : ℝ,
      Cap (2*α-1) p q ∧ 2*u ≤ 1+p ∧ 2*v ≤ 1+q ∧ t*A.f T i = u*x+v*y)
    (hw : α*x+y ≤ k) :
    k = α*x+y := by
  refine le_antisymm ((A.dual_iff T hc hl (add_nonneg (mul_nonneg ha hx) hy)).mpr ?_) hw
  intro i t hi
  obtain ⟨p,q,u,v,hp,hu,hv,he⟩ := htri i t hi
  rw [he]
  exact tag_no_gain hp hu hv hx hy hsize

/-- For the earlier decoder example both relative ranks can be
arbitrarily small in an exact ordinary sum of two tensors. -/
theorem mixed_cover {m D : ℝ} (hm : 0 < m) (hD : 0 < D)
    {hU vU hErr vTest : ℝ}
    (hu : 0 < hU) (hv : 0 < vU)
    (he : hErr ≤ 3*m*hU)
    (ht : vTest ≤ (6*D)*vU) :
    hErr / (m*D*hU) ≤ 3/D ∧ vTest / (m*(3*D)*vU) ≤ 2/m := by
  constructor
  · rw [div_le_div_iff₀ (by positivity) hD]
    linear_combination D*he
  · rw [div_le_div_iff₀ (by positivity) hm]
    linear_combination m*ht

end
end ABCHeight.CutDual

#print axioms ABCHeight.CutDual.midpoint_cap
#print axioms ABCHeight.CutDual.long_mask
#print axioms ABCHeight.CutDual.mixed_cover
