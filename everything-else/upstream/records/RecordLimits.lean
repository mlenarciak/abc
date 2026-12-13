import AllTies
import DyadicSeed

/-! The inverse optimization problem with a fixed multiplier. -/

namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark Filter

theorem maximizing_score {m : ℕ} (hm : 0 < m)
    {t : RawTriple} (ht : adjustedBest m t) :
    globalBest (adjusted m t - 1) t ∧ ratio (adjusted m t - 1) t = m := by
  refine ⟨⟨ht.1,fun v hv => ?_⟩,score_adjusted hm ht.1⟩
  rw [score_adjusted hm ht.1]
  by_contra! h
  have hh := (score_test_adjusted hm hv _).mp h
  rw [show 1+(adjusted m t-1) = adjusted m t by ring] at hh
  exact hh.not_ge (ht.2 _ hv)

/-- A single bound on m suffices for all larger multipliers. -/
theorem inverse_tail {ε : ℝ} (he : 0 < ε) {m : ℕ} (hm : 3^tower (smallest ε) ≤ m)
    {t : RawTriple} (ht : adjustedBest m t) : adjusted m t ≤ 1 + ε := by
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine (least_adjusted hm₀ ht _).mp ?_
  intro v hv
  exact (uniform he (minimal he) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))

theorem inverse_limit (f : ℕ → RawTriple) (hf : ∀ m, 0 < m → adjustedBest m (f m)) :
    Tendsto (fun m => adjusted m (f m)) atTop (nhds 1) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact hl.trans (adjusted_gt hm (hf m hm))
  · intro b hb
    let ε := (b-1)/2
    have he : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (3^tower (smallest ε))]
      with m hm h
    exact (inverse_tail he h (hf m hm)).trans_lt (by dsimp [ε]; linarith)

#print axioms maximizing_score
#print axioms inverse_tail
#print axioms inverse_limit

end ABCHeight.Direct
