import BrightQuarticPacking
import BrightKnownPNT

/-!
# Large abc ratios from a quartic perturbation of the logistic law

The existence of extreme triples does not use any abc upper estimate.
The two uniform lower bounds are stated for arbitrary real-valued
majorants, so there is no assumption concerning finiteness of the optimum.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC.Quantile.Quartic

theorem budgets : Family (exp 1.057994084) := by
  simpa only [div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using
    sharp.family (by positivity) primeCount

theorem extreme_67889 (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (6.7889 * √(log t.c) / log (log t.c)) < (t.c : ℝ) :=
  BrightABC.extreme packing B

lemma numerical : 6.78891681 < 4 * √(exp 1.057994084) := by
  have hs : (6.78891681 : ℝ) / 4 < √(exp 1.057994084) := by
    rw [lt_sqrt (by norm_num)]
    linarith [exponential_lower]
  linarith

theorem extreme {A : ℝ} (hA : 0 < A) (ha : A < 4 * √(exp 1.057994084)) (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (A * √(log t.c) / log (log t.c)) < (t.c : ℝ) :=
  budgets.large_ratio hA ha B

theorem extreme_678891681 (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (6.78891681 * √(log t.c) / log (log t.c)) < (t.c : ℝ) :=
  extreme (by norm_num) numerical B

theorem forward (K : ℝ → ℝ)
    (hK : ∀ s : ℝ, 1 < s → ∀ t : Triple, t.ratio s ≤ K s) :
    (exp 1.057994084 : EReal) ≤ liminf
      (fun u : ℝ => ((u * log (1 / u) ^ 2 * log (K (1 + u)) : ℝ) : EReal))
      (𝓝[>] 0) :=
  budgets.forward (exp_pos _) K hK

theorem inverse (s : ℝ → ℝ)
    (hs : ∀ m : ℝ, 0 < m → ∀ t : Triple, (t.H - log m) / t.R ≤ s m) :
    (exp 1.057994084 : EReal) ≤ liminf
      (fun m : ℝ => ((log m * log (log m) ^ 2 * (s m - 1) : ℝ) : EReal)) atTop :=
  budgets.inverse (exp_pos _) s hs

end BrightABC.Quantile.Quartic
