import WitnessTail

/-! A surplus in the logarithmic height estimate, including at the index boundary. -/
namespace ABCHeight.Direct
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Real TwoNorms.Benchmark Shift

theorem spare {δ : ℝ} (hd : 0 < δ) {j : ℕ} (hj : Adequate δ j)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=c) (hc : a.Coprime b)
    (hh : (tower j:ℝ) ≤ log c) :
    (1+δ/1000000) * log c < (1+δ) * log (radical (a*b*c)) := by
  let t : ℝ := (34.65735*j-73.51)/54
  let η := δ/(1+δ) * (999999/1000000)
  have hlo : (38:ℝ) ≤ j := by exact_mod_cast hj.1
  have ht : 23026/1000 ≤ t := by unfold t; linarith
  have ht' : 23 ≤ t := by linarith
  have hy : 0 < η := by unfold η; positivity
  have hl : 8/3 ≤ η*(t+1.7396) := by
    have h₀ : 0 ≤ ((j:ℝ)-38) * δ := by exact mul_nonneg (by linarith) hd.le
    unfold η t
    field_simp
    linarith only [h₀,hj.2,hd]
  have fit : Digits.cost (master t) ≤ (tower j:ℝ) := by
    apply master_fits ht' (show 1 ≤ j from le_trans (by decide : 1 ≤ 38) hj.1)
    rw [max_eq_right ht]
    have hlog := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show 0 ≤ 50 * (j:ℝ) by positivity)
    unfold t
    linarith only [hlog,hlo]
  have h := mul_lt_mul_of_pos_left
    (Shift.main ht' hy hl ha hb hs hc (fit.trans hh)) (by linarith : 0 < 1+δ)
  have e : (1+δ) * (1-η) = 1+δ/1000000 := by
    unfold η
    field_simp
    ring
  rwa [← mul_assoc, e] at h

def base : RawTriple := (1,1,2)

theorem base_ok : Admissible base := by decide

theorem base_score (δ : ℝ) : log (ratio δ base) = -δ * log 2 := by
  have hr : radical (1*1*2) = 2 := by
    rw [radical, show 1*1*2 = (2:ℕ)^1 by decide,
      Nat.primeFactors_prime_pow (by decide : (1:ℕ) ≠ 0) Nat.prime_two]
    simp
  unfold base
  rw [ratio_log δ (by decide : 0 < (2:ℕ)), hr]
  norm_num
  ring

theorem tower_million {j : ℕ} (hj : 38 ≤ j) : 1000000 ≤ tower j := by
  unfold tower
  have h : 20 ≤ ((2^((2^j)^50))^3 : ℕ) := by
    have hu : 2 ≤ ((2:ℕ)^j)^50 := by
      exact (show 2 ≤ (2:ℕ)^j from Nat.one_lt_two_pow (by omega)).trans
        (Nat.le_self_pow (by decide) _)
    exact (by decide : 20 ≤ ((2:ℕ)^2)^3).trans
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hu) _)
  exact (by decide : 1000000 ≤ 2^20).trans (Nat.pow_le_pow_right (by decide) h)

theorem strict_tail {δ : ℝ} (hd : 0 < δ) {j : ℕ} (hj : Adequate δ j)
    {t : RawTriple} (ht : Admissible t) (hh : (tower j:ℝ) ≤ log t.2.2) :
    ratio δ t < ratio δ base := by
  rw [← Real.log_lt_log_iff (ratio_pos δ ht) (ratio_pos δ base_ok), base_score]
  rcases t with ⟨a,b,c⟩
  change 0 < a ∧ 0 < b ∧ a+b=c ∧ a.Coprime b at ht
  rcases ht with ⟨ha,hb,hs,hc⟩
  have hbig : 1000000 ≤ log c := le_trans (by exact_mod_cast tower_million hj.1) hh
  rw [ratio_log δ (by omega : 0 < c)]
  linarith only [spare hd hj ha hb hs hc hh, mul_le_mul_of_nonneg_left hbig hd.le,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hd.le,hd]

#print axioms spare
#print axioms strict_tail

end ABCHeight.Direct
