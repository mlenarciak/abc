import BrightPrimes

/-!
# Sharp uniform multipliers and extreme triples from short vectors

`ShortVectorInput D` states the short-vector inequality only for the
congruence lattices in question. The density argument yielding it
for packing base D is separate. All constants after that assumption
are transferred with no loss at the endpoint in the liminf statements.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

def ShortVectorInput (D : ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ n : ℕ in atTop,
    Short (primes n) (D / exp 1 * a * ((n : ℝ) + 1) *
      (volume (primes n)) ^ (1 / ((n : ℝ) + 1)))

lemma Short.mono {s : Finset ℕ} {B C : ℝ} (h : Short s B) (hBC : B ≤ C) :
    Short s C := by
  obtain ⟨z, k, hk, hmod, hlen⟩ := h
  exact ⟨z, k, hk, hmod, hlen.trans hBC⟩

lemma ShortVectorInput.scaled {D : ℝ} (h : ShortVectorInput D) (hD : 0 < D)
    (hp : PrimeSlope) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n : ℕ in atTop,
      Short (primes n) (D * a ^ 5 * ((n : ℝ) ^ 2 * log n ^ 2)) := by
  have ha' : 0 < a := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h a ha, hp.root_bound ha,
    (hn.const_mul_atTop (sub_pos.mpr ha)).eventually (eventually_gt_atTop 1)]
    with n hs he hc
  have hna : (n : ℝ) + 1 ≤ a * n := by linarith
  apply hs.mono
  calc
    _ ≤ D / exp 1 * a * ((n : ℝ) + 1) * (exp 1 * a ^ 3 * n * log n ^ 2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ D / exp 1 * a * (a * n) * (exp 1 * a ^ 3 * n * log n ^ 2) := by gcongr
    _ = _ := by field_simp

lemma budget_slack {D q : ℝ} (hD : 0 < D) (hq : q < 2 / D) :
    ∃ a : ℝ, 1 < a ∧ q * D * a ^ 5 < 2 := by
  have hq' := (lt_div_iff₀ hD).mp hq
  have hc : Continuous (fun x : ℝ => q * D * x ^ 5) := by fun_prop
  have ht := (hc.continuousWithinAt (x := 1) (s := Set.Ioi 1)).eventually
    (gt_mem_nhds (show q * D * (1 : ℝ) ^ 5 < 2 by simpa))
  have hs : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact (hs.and ht).exists

theorem ShortVectorInput.family {D : ℝ} (h : ShortVectorInput D) (hD : 0 < D)
    (hp : PrimeSlope) : Family (2 / D) := by
  intro q hq hq'
  obtain ⟨a, ha, hslack⟩ := budget_slack hD hq'
  have ha' : 0 < a := by linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := ((log_power_small 2).comp hn).eventually
    (gt_mem_nhds (show 0 < 1 / (D * a ^ 5) by positivity))
  filter_upwards [h.scaled hD hp ha, he, hn.eventually (eventually_gt_atTop 0)]
    with n hs he hn
  have hsmall : D * a ^ 5 * ((n : ℝ) ^ 2 * log n ^ 2) < (n : ℝ) ^ 3 := by
    change log n ^ 2 / (n : ℝ) < 1 / (D * a ^ 5) at he
    have hc := (div_lt_div_iff₀ hn (by positivity)).mp he
    linarith [mul_lt_mul_of_pos_left hc (sq_pos_of_pos hn)]
  rw [← primes_card n]
  apply hs.window (primes_prime n) hq
  · simpa only [primes_card] using hsmall
  · rw [primes_card]
    linarith [mul_le_mul_of_nonneg_right hslack.le
      (show 0 ≤ (n : ℝ) ^ 2 * log n ^ 2 by positivity)]

/-- The conservative exponential constant used in the paper. -/
def packingBase : ℝ := 2 * exp (-1.05799)

theorem from_packing (h : ShortVectorInput packingBase)
    (hp : PrimeCountInput) : Family (exp 1.05799) := by
  have he : 2 / packingBase = exp 1.05799 := by
    unfold packingBase
    rw [exp_neg]
    field_simp
  rw [← he]
  exact h.family (by unfold packingBase; positivity) hp.slope

lemma sharp_numerical : 2.880575 < exp 1.05799 := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.05799) 12)
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma extreme_numerical : 6.7889 < 4 * √(exp 1.05799) := by
  have hs : (6.7889 : ℝ) / 4 < √(exp 1.05799) := by
    rw [lt_sqrt (by norm_num)]
    linarith [sharp_numerical]
  linarith

theorem large_67889 (h : ShortVectorInput packingBase) (hp : PrimeCountInput) (B : ℝ) :
    ∃ t : Triple, B < log t.c ∧
      (radical (t.a * t.b * t.c) : ℕ) *
        exp (6.7889 * √(log t.c) / log (log t.c)) < (t.c : ℝ) :=
  (from_packing h hp).large_ratio (by norm_num) extreme_numerical B

end BrightABC
