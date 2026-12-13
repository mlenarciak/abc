module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import QuadArch
public import SharpScale
import all OAI.NumberTheory.ABC.Rational.ProbesArch
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
public import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import OAI.NumberTheory.ABC.Residual.HassePower
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
The divisibility gain is charged at the nominal degree of each block.
Grouping and rounding are paid against the common degree T.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

variable [WeakSide]

open ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational Probes

open MvPolynomial

variable {E T J n U : ℕ} {τ δ u : ℝ}

lemma block_dvd (G : Factors E n) {σ : Type} (F : Form σ E)
    (z : σ → ℤ) (ℓ) (hg : ∀ x, eval z (F.g ℓ x) = G.g x) (r c) :
    (G.divisor (charge u ℓ) (nominal T u ℓ) J : ℤ) ∣ probe F u T J z ℓ r c := by
  rw [probe_apply]
  split
  case isFalse => exact dvd_zero _
  unfold Form.h Factors.divisor remain
  rw [coeff_translate, Nat.cast_prod]
  simp_rw [Nat.cast_pow, ← hg, ← map_pow, ← map_prod]
  exact map_dvd _ (Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ c.le)

omit [WeakSide] in
private lemma remain_bound (hτ : 0 ≤ τ) (hJ : 3 * (J : ℝ) + 1 ≤ τ * T) (x : Fin E) :
    U * (((1 / 2) - 2*δ) * powIdx x - (1 / 2)) - τ*T*powIdx x ≤ remain δ U J x := by
  have hu : (quota δ U x : ℝ) ≤ (remain δ U J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota δ U x ≤ remain δ U J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + τ * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((U : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * δ * powIdx x))).le

omit [WeakSide] in
lemma divisor_bound (G : Factors E n) (hτ : 0 ≤ τ) (hJ : 3 * (J : ℝ) + 1 ≤ τ * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ τ / 3) (hU : (U : ℝ) ≤ 2*T) :
    U * ((log n - log (radical n)) / 2 - 2 * δ * log n) - 2*τ*T*log n
      ≤ log (G.divisor δ U J) := by
  have hp := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hn)
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (τ / 3) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hp))
  calc
    _ ≤ U * ((1 / 2 - 2*δ) * log n - 1 / 2 * ∑ x, log (G.g x)) - τ*T*log n := by
      linear_combination (U : ℝ) / 2 * hover + τ*log n/6 * hU +
        (2/3)* (T:ℝ) * log n * hτ
    _ = ∑ x, (U * ((1 / 2 - 2*δ) * powIdx x - 1 / 2) - τ*T*powIdx x) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [Factors.divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_bound hτ hJ x) (G.log_nonneg x))

end ABCHeight.Quad
