import IndexComparison

/-!
The witness (1,8,9) dominates the entire tail at the same reduced threshold.
Works for every positive real increment. The symbols for triples and ratios
are those of the effective statement of OpenAI.
-/
namespace ABCHeight.Direct

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective TwoNorms.Benchmark Real

def witness : RawTriple := (1,8,9)

theorem witness_ok : Admissible witness := by decide

private theorem rad_pos (u : ℕ) : 0 < (radical u : ℝ) := by
  have h : 0 < radical u :=
    Finset.prod_pos fun _ hy => (Nat.prime_of_mem_primeFactors hy).pos
  exact_mod_cast h

theorem ratio_log (ε : ℝ) {a b c : ℕ} (hc : 0 < c) :
    log (ratio ε (a,b,c)) = log c - (1+ε) * log (radical (a*b*c)) := by
  have hr := rad_pos (a*b*c)
  change log ((c:ℝ) / (radical (a*b*c):ℝ) ^ (1+ε)) = _
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hr]

theorem ratio_pos (ε : ℝ) {t : RawTriple} (ht : Admissible t) : 0 < ratio ε t := by
  rcases t with ⟨a,b,c⟩
  change 0 < a ∧ 0 < b ∧ a+b=c ∧ a.Coprime b at ht
  rcases ht with ⟨ha,hb,hc,_⟩
  have : 0 < c := by omega
  have hr := rad_pos (a*b*c)
  change 0 < (c:ℝ) / (radical (a*b*c):ℝ) ^ (1+ε)
  positivity

theorem witness_log (ε : ℝ) :
    log (ratio ε witness) = 2*log 3 - (1+ε)*(log 2 + log 3) := by
  have hr : radical (1*8*9) = 6 := by
    rw [radical, show 1*8*9=(2:ℕ)^3*3^2 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide : (3:ℕ) ≠ 0) Nat.prime_two,
      Nat.primeFactors_prime_pow (by decide : (2:ℕ) ≠ 0) Nat.prime_three]
    norm_num
  unfold witness
  rw [ratio_log ε (by decide : 0 < (9:ℕ)), hr]
  norm_num
  rw [show (9:ℝ) = 3^2 by norm_num, show (6:ℝ) = 2*3 by norm_num,
    Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
  norm_num

theorem tower_big (j : ℕ) : 8 ≤ tower j := by
  unfold tower
  have hh : 2 ≤ 2 ^ ((2 ^ j) ^ 50 : ℕ) := by
    exact Nat.one_lt_two_pow (by positivity)
  have hc : 3 ≤ (2 ^ ((2 ^ j) ^ 50 : ℕ)) ^ 3 := by
    exact (by decide : 3 ≤ 2^3).trans (Nat.pow_le_pow_left hh 3)
  exact (by decide : 8 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hc)

/-- One explicit witness suffices for all positive increments. -/
theorem witness_dominates {ε : ℝ} (he : 0 < ε) {j : ℕ} (hj : Adequate ε j)
    {t : RawTriple} (ht : Admissible t) (hh : (tower j:ℝ) ≤ log t.2.2) :
    ratio ε t < ratio ε witness := by
  rw [← Real.log_lt_log_iff (ratio_pos ε ht) (ratio_pos ε witness_ok), witness_log]
  rcases t with ⟨a,b,c⟩
  change 0 < a ∧ 0 < b ∧ a+b=c ∧ a.Coprime b at ht
  rcases ht with ⟨ha,hb,hs,hc⟩
  have hcpos : 0 < c := by omega
  rw [ratio_log ε hcpos]
  change (tower j:ℝ) ≤ log c at hh
  have h₂ : log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have h₃ : 109/100 ≤ log 3 := by linarith [Real.log_three_gt_d9]
  have h₄ : log 3 ≤ 11/10 := by linarith [Real.log_three_lt_d9]
  by_cases h : ε ≤ 1/5
  · have hpos : 0 ≤ log 2+log 3 := by positivity
    have hc' := shifted he hj ha hb hs hc hh
    linarith only [hc', mul_le_mul_of_nonneg_right h hpos, h₂,h₃]
  · have hlow : Adequate (1/8) j := by
      have hj' : 38 ≤ (j:ℝ) := by exact_mod_cast hj.1
      exact ⟨hj.1,by linarith⟩
    have hc' := shifted (by norm_num) hlow ha hb hs hc hh
    have hhigh : 8 ≤ log c := le_trans (by exact_mod_cast tower_big j) hh
    have hmain : log c - (1+ε)*log (radical (a*b*c)) < -(ε*log c/3) := by
      linarith only [mul_lt_mul_of_pos_left hc' (by linarith : 0 < 1+ε),
        mul_nonneg (by linarith : 0 ≤ 5*ε-1) (by linarith : 0 ≤ log c)]
    linarith only [hmain, mul_le_mul_of_nonneg_left hhigh he.le,
      mul_le_mul_of_nonneg_left (add_le_add h₂ h₄) he.le, he, h₂, h₃]

#print axioms witness_dominates

end ABCHeight.Direct
