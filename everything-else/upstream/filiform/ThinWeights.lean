module

public import ThinRecover
public import OAI.NumberTheory.ABC.Decoder.OrbitWeights
import all ThinRecover
import all Axis
import all OAI.NumberTheory.ABC.Decoder.OrbitProof

/-!
Weight estimates for the projected cell. The horizontal component costs
one unit of Carnot weight, so completing a known block after translation
preserves the triangular degree bounds.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Fil
open OAI.LinearAlgebra NormalForm MvPolynomial OAI.NumberTheory.ABC.Witt

variable {s : ℕ} (p : ℕ) [Fact p.Prime] {σ : Type} {w : σ → ℝ}
  {x : Slot s → MvPolynomial σ (ZMod p)}
  {g h : G s (W p s (MvPolynomial σ (ZMod p)))}

private theorem degree_extend (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (cell p (extend x)) := by
  apply hasDegree_cell
  intro v
  unfold extend
  split
  next h => exact hx ⟨v.root,v.idx,v.lt,h⟩
  · exact Deg.zero

private theorem low_extend (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p (extend x)) := by
  apply isSmall_cell
  intro v
  unfold extend
  split
  next h => exact hx ⟨v.root,v.idx,v.lt,h⟩
  · exact Low.zero

private theorem degree_fill (hg : HasDegree w g) (hh : HasDegree w h) :
    HasDegree w (fill g h) := by
  intro r
  rw [entry_fill]
  split
  · exact hg r
  · exact hh r

private theorem low_fill (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (fill g h) := by
  intro r
  rw [entry_fill]
  split
  · exact hg r
  · exact hh r

variable [Fact (2 ≤ s)] [NeZero s]

public theorem degree_section (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (sectionPt p x) := by
  refine degree_fill p (degree_extend p hx) (hasDegree_scaled p _ (WDeg.teich ?_))
  simpa only [mark, carnot, smallWt, key_step, Nat.cast_one, Fin.val_zero,
    pow_zero, one_mul] using hx (mark s)

public theorem low_section (hw : ∀ i, 0 ≤ w i) (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (sectionPt p x) := by
  refine low_fill p (low_extend p hx) (isSmall_axis p _ hw (WLow.teich ?_))
  simpa only [mark, smallWt, Fin.val_zero, pow_zero] using hx (mark s)

private theorem degree_complete (a : G s ℤ) (hx : ∀ v, Deg w (carnot p v) (x v)) :
    HasDegree w (complete p a x) := by
  refine degree_fill p (degree_extend p hx)
    ((hasDegree_liftZ p a).mul (hasDegree_scaled p _ (WDeg.teich ?_)))
  have he : Deg w 1 (x (mark s)) := by
    simpa only [mark, carnot, smallWt, key_step, Nat.cast_one, Fin.val_zero,
      pow_zero, one_mul] using hx (mark s)
  rw [← map_intCast (C (σ := σ) (R := ZMod p))]
  exact he.sub (Deg.C zero_le_one)

end OAI.NumberTheory.ABC.Decoder.Fil
