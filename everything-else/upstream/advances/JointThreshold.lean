import JointABC
import OAI.NumberTheory.ABC.Rational.Deduction
import ShiftCost
import WeightedOddRadical

/-! All primitive positive sums and the weighted quartic consequence. -/

namespace ABCHeight.Joint

open ABCHeight.Shift

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open Real TwoNorms.Benchmark Digits WeightedABC

noncomputable def clock (t : ℝ) : ℝ := t + 27868/10000

theorem clock_pos {t : ℝ} (ht : 23 ≤ t) : 0 < clock t := by unfold clock; linarith

private theorem master_cost {t : ℝ} (ht : 23 ≤ t) :
    326250 * (clock t)^2 ≤ master t := by
  have ht0 : 0 < t := by linarith
  have h := Real.pow_div_factorial_le_exp t ht0.le 17
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23) ht 15
  have h₁ : (326250:ℝ)*2*355687428096000 ≤ t^15 := by linarith only [hl]
  have hc : (clock t)^2 ≤ 2*t^2 := by
    have hu : clock t ≤ 5/4*t := by unfold clock; linarith
    linarith only [pow_le_pow_left₀ (clock_pos ht).le hu 2, sq_nonneg t]
  have h₂ : 326250*(clock t)^2 ≤ t^17/355687428096000 := by
    linarith only [hc, mul_le_mul_of_nonneg_right h₁ (sq_nonneg t)]
  norm_num [Nat.factorial] at h
  exact h₂.trans (h.trans ((Real.le_log_iff_exp_le (master_pos t)).mp (master_log t)))

private theorem overhead {t η : ℝ} (ht : 23 ≤ t) (h : 2.56 ≤ η * clock t) :
    58/(master t : ℝ) ≤ η/(10000 * clock t) := by
  have ht0 := clock_pos ht
  calc
    _ ≤ 58/(326250*(clock t)^2) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (master_cost ht)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right h ht0.le,ht0]

theorem budget {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 2.56 ≤ η*(t+1.5067)) :
    (2.56 + 1.28*η)/length (master t) + 58/(master t:ℝ) ≤ η := by
  have ht0 := clock_pos ht
  have hτ := overhead ht (by unfold clock; linarith : 2.56 ≤ η*clock t)
  have hc : clock t ≤ length (master t) := add_le_add (master_log t) le_rfl
  apply (add_le_add (div_le_div_of_nonneg_left (by positivity) ht0 hc :
    (2.56 + 1.28*η)/length (master t) ≤ _) hτ).trans
  field_simp
  unfold clock
  linarith

/-- Uniform radical inequality at the new length threshold. -/
theorem main {t η : ℝ} (ht : 23 ≤ t) (hη : 0 < η) (h : 2.56 ≤ η*(t+1.5067))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : cost (master t) ≤ log c) :
    (1-η)*log c < log (radical (a*b*c)) := by
  have h₁ := improved (master_ge t) ha hb hadd cop hH
  have h₂ := mul_le_mul_of_nonneg_right (budget ht hη h) (log_natCast_nonneg c)
  have h₃ : 0 < 1-1.28/length (master t) := by
    have hu := length_lo (master_ge t)
    rw [sub_pos,div_lt_iff₀ (by linarith)]
    linarith
  apply lt_of_mul_lt_mul_left _ h₃.le
  unfold length at *
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem cost_64 : cost (master 39.454) ≤ (tower 64 : ℝ) := by
  apply master_fits (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem cost_511 : cost (master 326.174) ≤ (tower 511 : ℝ) := by
  apply master_fits (by norm_num) (by decide)
  norm_num
  linarith only [Real.log_two_gt_d9]

theorem sixteenth_64 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c)
    (cop : a.Coprime b) (hH : (tower 64:ℝ) ≤ log c) :
    15/16*log c < log (radical (a*b*c)) := by
  rw [show (15:ℝ)/16 = 1 - 1/16 by norm_num]
  exact main (by norm_num : (23:ℝ) ≤ 39.454) (by norm_num) (by norm_num)
    ha hb hadd cop (cost_64.trans hH)

/-- The odd radical estimate needs no restriction on divisibility by three. -/
theorem quartic_of_odd {t δ : ℝ} (ht : 23 ≤ t) (hδ : 0 < δ)
    (h : 20.48 ≤ δ*(t+1.5067))
    {r s : ℕ} (hs : 0 < s) (hr : s < r) (cop : r.Coprime s) (ho : Odd r) (hp : Odd s)
    (hex : W r s ≤ (r:ℝ)^(4-δ)) :
    8*log r < cost (master t) := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans hr)
  have he : s^8 < r^8 := Nat.pow_lt_pow_left hr (by decide)
  have ha : s^8 + (r^8-s^8) = r^8 := by omega
  have hc : Nat.Coprime (s^8) (r^8-s^8) := by
    apply Nat.coprime_self_add_right.mp
    rw [ha]
    exact (cop.symm.pow_left 8).pow_right 8
  by_contra! hbig
  have hL : cost (master t) ≤ log (r^8 : ℕ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    exact hbig
  have hR := main ht (show 0 < δ/8 by positivity) (by linarith only [h]) (pow_pos hs 8)
    (show 0 < r^8-s^8 by omega) ha hc hL
  have hpos : 0 < ((UniqueFactorizationMonoid.radical (s^8 * (r^8-s^8) * r^8) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.radical_pos _)
  have hc' := Real.log_le_log hpos ((odd_radical hs hr ho hp).trans
    (mul_le_mul_of_nonneg_left hex (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hr0] at hc'
  rw [Nat.radical_eq_prod_primeFactors] at hc'
  rw [Nat.cast_pow, Real.log_pow] at hR
  unfold OAI.NumberTheory.ABC.radical at hR
  simp only [Nat.cast_ofNat, id_eq] at hc' hR
  exact hR.not_ge (hc'.trans (by ring_nf; exact le_rfl))

theorem weighted {t δ : ℝ} (ht : 23 ≤ t) (hδ : 0 < δ)
    (h : 20.48 ≤ δ*(t+1.5067))
    {r s : ℕ} (hrs : Allowed r s) (hex : W r s ≤ (r:ℝ)^(4-δ)) :
    8*log r < cost (master t) := by
  obtain ⟨hs,hr,cop,ho,hp,_⟩ := hrs
  exact quartic_of_odd ht hδ h hs hr cop ho hp hex

theorem quartic_511_odd {r s : ℕ} (hs : 0 < s) (hr : s < r)
    (cop : r.Coprime s) (ho : Odd r) (hp : Odd s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 511:ℝ) :=
  (quartic_of_odd (by norm_num : (23:ℝ) ≤ 326.174) (by norm_num) (by norm_num)
    hs hr cop ho hp hex).trans_le cost_511

theorem quartic_511 {r s : ℕ} (hrs : Allowed r s)
    (hex : W r s ≤ (r:ℝ)^(4-(1:ℝ)/16)) :
    8*log r < (tower 511:ℝ) :=
  (weighted (by norm_num : (23:ℝ) ≤ 326.174) (by norm_num) (by norm_num)
    hrs hex).trans_le cost_511

#print axioms main
#print axioms sixteenth_64
#print axioms quartic_of_odd
#print axioms quartic_511
#print axioms quartic_511_odd

end ABCHeight.Joint
