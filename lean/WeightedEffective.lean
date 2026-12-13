import BenchmarkEffective
import WeightedOddRadical

/-!
An effective endpoint for all moving quartic kernels.
The strict logarithmic inequality lets the exponent loss equal 512000 / m.
-/
namespace WeightedABC
open Real TwoNorms.Benchmark UniqueFactorizationMonoid

theorem large_weight (hlog : LogRadicalBound)
    {r s m : ℕ} (hrs : Allowed r s) (hm : 128000 < m)
    {ε : ℝ} (he : 512000 ≤ ε * (m : ℝ))
    (hbig : (tower m : ℝ) ≤ 8 * log (r : ℝ)) :
    (r : ℝ) ^ (4 - ε) < W r s := by
  obtain ⟨hs, h, hcop, ho, hp, _⟩ := hrs
  have hr : 1 < r := by omega
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hm' : (128000 : ℝ) < m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  let η := (64000 : ℝ) / m
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 / 2 := (div_lt_iff₀ hm0).mpr (by linarith)
  have he' : 8 * η ≤ ε := by
    unfold η
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hm0).mpr (by linarith)
  have hceil : ⌈64000 / η⌉₊ = m := by
    rw [show (64000 : ℝ) / η = m by unfold η; field_simp, Nat.ceil_natCast]
  have h8 : s^8 < r^8 := Nat.pow_lt_pow_left h (by decide)
  have ha : s^8 + (r^8-s^8) = r^8 := by omega
  have hcp : Nat.Coprime (s^8) (r^8-s^8) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (hcop.symm.pow_left 8).pow_right 8
  have H := hlog η hη hη' (s^8) (r^8-s^8) (r^8) (pow_pos hs _) (by omega) ha hcp
  have hrad (n : ℕ) : n.primeFactors.prod id = radical n :=
    Nat.radical_eq_prod_primeFactors.symm
  rw [hceil, Nat.cast_pow, Real.log_pow, hrad] at H
  norm_num only [Nat.cast_ofNat] at H
  have hR : 0 < ((radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos _)
  have H1 := H hbig
  by_contra! hsmall
  have H2 := Real.log_le_log hR ((odd_radical hs h ho hp).trans
    (mul_le_mul_of_nonneg_left hsmall (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hr0] at H2
  push_cast at H2
  linarith [mul_le_mul_of_nonneg_right he' (Real.log_pos hr').le]

/-- Every weak exception lies in a finite search region. -/
theorem effective_region (hlog : LogRadicalBound)
    {r s m : ℕ} (hrs : Allowed r s) (hm : 128000 < m)
    {ε : ℝ} (he : 512000 ≤ ε * (m : ℝ))
    (hex : W r s ≤ (r : ℝ) ^ (4 - ε)) :
    r^8 < 3 ^ tower m := by
  have hl : 8 * log (r : ℝ) < tower m :=
    lt_of_not_ge (fun hb => not_lt_of_ge hex (large_weight hlog hrs hm he hb))
  have hr : 0 < r := hrs.1.trans hrs.2.1
  have h3 : 1 ≤ log 3 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact Real.exp_one_lt_three.le
  have hh : log ((r:ℝ)^8) < log ((3:ℝ)^tower m) := by
    rw [Real.log_pow, Real.log_pow]
    push_cast
    exact hl.trans_le (le_mul_of_one_le_right (by positivity) h3)
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh

noncomputable def parameter (ε : ℝ) : ℕ := max 128001 ⌈512000 / ε⌉₊

theorem explicit_exception (hlog : LogRadicalBound)
    {ε : ℝ} (hε : 0 < ε) {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r : ℝ) ^ (4 - ε)) :
    r^8 < 3 ^ tower (parameter ε) := by
  apply effective_region hlog hrs (by unfold parameter; omega) _ hex
  rw [mul_comm]
  apply (div_le_iff₀ hε).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

#print axioms large_weight
#print axioms effective_region
#print axioms explicit_exception

end WeightedABC
