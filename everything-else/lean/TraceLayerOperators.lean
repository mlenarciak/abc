import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
The degree gap from raising and lowering operators on a capped layer.
The relations are stated on each layer, without choosing orthonormal bases.
-/

namespace TraceLayerOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Difference of squared neighboring raising coefficients.
The terms at the bottom and top vanish automatically. -/
theorem one_site_commutator (m t : K) :
    (t+1) * (m-(t+1)) - t * (m-t) = m-1-2*t := by
  ring

/-- Raising by h degrees shifts the UD spectrum by h(N−2d−h+1). -/
theorem raise_spectral_shift (N : K) (U D : Module.End K V)
    (layer : ℕ → Submodule K V)
    (hU : ∀ i w, w ∈ layer i → U w ∈ layer (i+1))
    (hDU : ∀ i w, w ∈ layer i →
        D (U w) = U (D w) + (N - 2 * (i : K)) • w)
    (d h : ℕ) (v : V) (hv : v ∈ layer d) (lam : K)
    (he : U (D v) = lam • v) :
    (U^h) v ∈ layer (d+h) ∧
    U (D ((U^h) v)) =
      (lam + h * (N - 2 * d - h + 1)) • ((U^h) v) := by
  induction h with
  | zero => simp [hv, he]
  | succ h ih =>
    rw [pow_succ', Module.End.mul_apply]
    have hn : d + h.succ = (d + h)+1 := by omega
    constructor
    · rw [hn]
      exact hU _ _ ih.1
    · rw [hDU _ _ ih.1, ih.2, ← add_smul, map_smul]
      push_cast
      congr 1
      ring

/-- The arithmetic inequality giving the positive spectral band. -/
theorem raise_spectral_lower [LinearOrder K] [IsStrictOrderedRing K]
    (N d h lam gap : K) (hgap : 0 ≤ gap)
    (hhd : gap ≤ h) (hh : 2 * (d+h) ≤ N) (hl : 0 ≤ lam) :
    gap^2 ≤ lam + h * (N - 2*d - h + 1) := by
  have hp := mul_le_mul hhd (show gap ≤ N - 2*d - h + 1 by linarith)
    hgap (hgap.trans hhd)
  nlinarith

end TraceLayerOperators
