import BrightPacking
import PrimeNumberTheoremAnd.Catalan.Consequences

/-!
# Optional discharge of the classical PNT

The second import is the proven Chebyshev asymptotic in the
Lean 4.34.1 port of PrimeNumberTheoremAnd. The dependency is
separate from the Mathlib-only transfer.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

open Asymptotics

theorem primeCount : PrimeCountInput := by
  have he : ∀ᶠ x : ℝ in atTop, id x ≠ 0 := eventually_ne_atTop 0
  have ht := (isEquivalent_iff_tendsto_one he).mp CatalanPNT.chebyshev_asymptotic
  have hi := Chebyshev.integral_theta_div_log_sq_isLittleO.tendsto_div_nhds_zero
  have h := ht.add hi
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hl := log_pos (show 1 < x by linarith)
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx.le]
  rw [Pi.div_apply, id_eq]
  field_simp

theorem extreme (h : DensityInput packingBase) (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (6.7889 * √(log t.c) / log (log t.c)) < (t.c : ℝ) :=
  h.extreme primeCount B

theorem forward (h : DensityInput packingBase)
    (K : ℝ → ℝ) (hK : ∀ s : ℝ, 1 < s → ∀ t : Triple, t.ratio s ≤ K s) :
    (exp 1.05799 : EReal) ≤ liminf
      (fun u : ℝ => ((u * log (1 / u) ^ 2 * log (K (1 + u)) : ℝ) : EReal))
      (𝓝[>] 0) :=
  h.forward primeCount K hK

theorem inverse (h : DensityInput packingBase)
    (s : ℝ → ℝ)
    (hs : ∀ m : ℝ, 0 < m → ∀ t : Triple, (t.H - log m) / t.R ≤ s m) :
    (exp 1.05799 : EReal) ≤ liminf
      (fun m : ℝ => ((log m * log (log m) ^ 2 * (s m - 1) : ℝ) : EReal)) atTop :=
  h.inverse primeCount s hs

end BrightABC
