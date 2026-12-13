import BenchmarkHeight

/-!
The effective input uses the exact threshold and prime-factor convention of
`OAI.NumberTheory.ABC.Effective.log_radical_bound`. The huge tower is always
kept symbolic. Its inner exponent is 170667 on the benchmark.
-/
namespace TwoNorms.Benchmark
open Real

def tower (n : ℕ) : ℕ := 2 ^ ((2 ^ ((2 ^ n) ^ 50)) ^ 3 : ℕ)

theorem tower_large {n : ℕ} (hn : 1 ≤ n) : 16777216 ≤ tower n := by
  have h1 : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have h2 : 2 ≤ (2 ^ n) ^ 50 :=
    h1.trans (Nat.le_self_pow (by decide : 50 ≠ 0) _)
  have h3 : 4 ≤ 2 ^ ((2 ^ n) ^ 50) := Nat.pow_le_pow_right (by decide : 0 < 2) h2
  have h4 : 24 ≤ (2 ^ ((2 ^ n) ^ 50)) ^ 3 :=
    (by decide : 24 ≤ (4 : ℕ) ^ 3).trans (Nat.pow_le_pow_left h3 _)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h4

def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (tower ⌈64000 / η⌉₊ : ℝ) ≤ log c →
    (1 - η) * log c < log (((a * b * c).primeFactors.prod id : ℕ) : ℝ)

theorem index_of_log_radical (hlog : LogRadicalBound) {b h : ℕ} (hh : Hits b h) :
    6 * b < tower 170667 := by
  refine hit_index_bound hh (tower_large (by decide)) ?_
  have H := hlog (64000 / 170667) (by norm_num) (by norm_num)
    (A b) 1 (F b) (A_pos b) (by decide) (triple_sum b) (Nat.coprime_one_right _)
  rw [show ⌈64000 / (64000 / 170667 : ℝ)⌉₊ = 170667 by norm_num] at H
  unfold R
  rw [Nat.radical_eq_prod_primeFactors]
  exact H

theorem finite_of_log_radical (hlog : LogRadicalBound) :
    {b : ℕ | ∃ d, Hits b d}.Finite := by
  apply (Set.finite_Iio (tower 170667)).subset
  rintro b ⟨d,hd⟩
  exact lt_of_le_of_lt (by omega : b ≤ 6 * b) (index_of_log_radical hlog hd)

#print axioms index_of_log_radical
#print axioms finite_of_log_radical

end TwoNorms.Benchmark
