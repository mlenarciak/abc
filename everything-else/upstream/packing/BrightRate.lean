import BrightWeight
/-! Passage from the finite polynomial dimension to an exponential rate. -/
noncomputable section
namespace BrightABC.Compress
open Filter Real

variable {J : Type} [Fintype J]

def rate (w : Weight) (j : J → ℕ) (a : J → ℝ) : ℝ :=
  log w.Z - ∑ i, a i * log (w.r (j i))

theorem eventually_rate (w : Weight) (j : J → ℕ) (a : J → ℝ)
    {ε C δ : ℝ} (hε : 0 < ε) (hc : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (d : J → ℕ), (∀ i, (d i : ℝ) ≤ a i * n) →
      ε * m * (∏ i, w.r (j i) ^ d i) ≤ C * (2 ^ Fintype.card J * w.Z ^ n) →
      (m : ℝ) ≤ exp (n * (rate w j a + δ)) := by
  let c := log C + (Fintype.card J : ℝ) * log 2 - log ε
  have hw : 0 < w.Z := by linarith [w.one_le]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (c / δ))] with n hn
  intro m d hd hk
  by_cases hm : m = 0
  · simp [hm, (Real.exp_pos _).le]
  have hm' : 0 < (m : ℝ) := by positivity
  have hmag (i : J) : 0 < w.r (j i) ^ d i := pow_pos (w.pos _) _
  have hp := Finset.prod_pos (s := Finset.univ) fun i _ => hmag i
  have ht := log_le_log (mul_pos (mul_pos hε hm') hp) hk

  rw [log_mul (mul_pos hε hm').ne' hp.ne', log_mul hε.ne' hm'.ne',
    log_prod (fun i _ => (hmag i).ne'), log_mul hc.ne' (by positivity),
    log_mul (by positivity) (by positivity)] at ht
  simp only [log_pow] at ht
  have hf : n * (∑ i, a i * log (w.r (j i))) ≤ ∑ i, d i * log (w.r (j i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr : log (w.r (j i)) ≤ 0 :=
      log_nonpos (w.pos _).le ((w.mono (Nat.zero_le _)).trans w.zero.le)
    rw [← mul_assoc, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonpos_right (hd i) hr
  have hh := (div_le_iff₀ hδ).mp hn
  dsimp only [c] at hh
  rw [← log_le_iff_le_exp hm']
  unfold rate
  linarith

end BrightABC.Compress
