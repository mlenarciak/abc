import OptimalTower

/-!
Direct inversion of the unmodified OpenAI effective parameter conditions.
All logarithms are natural. The two sides of the comparison differ only by
a term exponentially small in the reciprocal log loss.
-/
namespace ABCHeight
open Real UniqueFactorizationMonoid

noncomputable def L (H : ℝ) : ℝ := log (log (log H))

private theorem rounding {η : ℝ} (hη : 0 < η) (hi : η ≤ 1) :
    4000/η ≤ log (length η) ∧ log (length η) ≤ 4000/η + exp (-(4000/η)) := by
  have hs : 0 < (length η : ℝ) := by linarith [length_min hη hi]
  constructor
  · rw [Real.le_log_iff_exp_le hs]
    exact Nat.le_ceil _
  rw [Real.log_le_iff_le_exp hs, exp_add]
  calc
    _ ≤ exp (4000/η) + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
    _ = exp (4000/η) * (exp (-(4000/η)) + 1) := by
      rw [mul_add, ← exp_add, add_neg_cancel, exp_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

theorem sharp_scale {η : ℝ} (hη : 0 < η) (hi : η ≤ 1) :
    1200000/η + log 10000 < L (threshold η) ∧
    L (threshold η) ≤ 1200000/η + log 10000 + 302*exp (-(4000/η)) := by
  let s := length η
  let y := (s:ℝ)^300
  let ρ := exp (-(4000/η))
  have hs : (1:ℝ) ≤ s := by unfold s; linarith [length_min hη hi]
  have hs0 : 0 < (s:ℝ) := by linarith
  have hy : 0 < y := pow_pos hs0 _
  have he : 0 < ρ := exp_pos _
  have hsy : (s:ℝ) ≤ y := le_self_pow₀ hs (by decide)
  have hc : 1 ≤ y * ρ := by
    calc
      _ = exp (4000/η) * ρ := by unfold ρ; rw [← exp_add, add_neg_cancel, exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans hsy) he.le
  have hT : 10000*y < log (log (threshold η)) := by
    rw [log_threshold]
    have h := (log_digits s).1
    change y ≤ log (digits (length η)) at h
    linarith only [h, Real.log_pos (by norm_num : (1:ℝ) < 1000)]
  have hT' : log (log (threshold η)) ≤ 10000*y * exp (2*ρ) := by
    rw [log_threshold]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
    have h := (log_digits s).2
    change log (digits (length η)) ≤ y+1 at h
    linarith only [h,hc,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)]
  have ly : log (10000*y) = log 10000 + 300*log s := by
    unfold y
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hA := Real.log_lt_log (by positivity) hT
  have hB := Real.log_le_log (lt_trans (by positivity) hT) hT'
  rw [Real.log_mul (by positivity) (exp_pos _).ne', log_exp] at hB
  rw [ly] at hA hB
  have h1 : 4000/η ≤ log s := (rounding hη hi).1
  have h2 : log s ≤ 4000/η + ρ := (rounding hη hi).2
  have h3 : 1200000/η = 300*(4000/η) := by ring
  change _ < log (log (log (threshold η))) ∧ log (log (log (threshold η))) ≤ _ + 302*ρ
  constructor <;> linarith only [h1,h2,h3,hA,hB]

theorem scale_upper {η : ℝ} (hη : 0 < η) (hi : η ≤ 1) :
    L (threshold η) ≤ 1200000/η + 10 := by
  have hb : 4000 ≤ (4000:ℝ)/η := (le_div_iff₀ hη).mpr (by linarith)
  have he : exp (-(4000/η)) ≤ 1/4000 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4000/η)])
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<10000)
    (show (10000:ℝ) ≤ 2^14 by norm_num)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  linarith only [hl,Real.log_two_lt_d9,(sharp_scale hη hi).2,he]

private theorem threshold_big (η : ℝ) : exp 1 < threshold η := by
  have h : (1:ℝ) ≤ digits (length η) := by
    unfold digits
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  rw [threshold, cost, exp_lt_exp]
  linarith [one_le_pow₀ (n := 10000) h]

theorem of_scale {η H : ℝ} (hη : 0 < η) (hi : η ≤ 1)
    (hH : exp 1 < H) (h : 1200000/η + 10 ≤ L H) :
    threshold η ≤ H := by
  have hL := (scale_upper hη hi).trans h
  have hu := (exp_pos 1).trans hH
  have ht := (exp_pos 1).trans (threshold_big η)
  have hh := (Real.lt_log_iff_exp_lt ht).mpr (threshold_big η)
  have hk := (Real.lt_log_iff_exp_lt hu).mpr hH
  unfold L at hL
  rw [Real.log_le_log_iff (log_pos hh) (log_pos hk),
      Real.log_le_log_iff (by linarith) (by linarith),
      Real.log_le_log_iff ht hu] at hL
  exact hL

theorem inverted {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hadd : a+b=c) (cop : a.Coprime b)
    (hc : exp 1 < log c) (h : 1200010 ≤ L (log c)) :
    (log c - log (OAI.NumberTheory.ABC.radical (a*b*c))) * (L (log c) - 10) < 1200000 * log c := by
  let x := L (log c) - 10
  have hx : 0 < x := by unfold x; linarith
  let η := 1200000 / x
  have hη : 0 < η := by unfold η; positivity
  have hi : η ≤ 1 := (div_le_iff₀ hx).mpr (by unfold x; linarith)
  have hh : 1200000/η + 10 ≤ L (log c) := by
    rw [show (1200000:ℝ)/η = x by unfold η; field_simp]
    unfold x
    linarith
  have H := radical_bound hη hi ha hb hadd cop (of_scale hη hi hc hh)
  have H' := mul_lt_mul_of_pos_right H hx
  have hm : η * x = 1200000 := div_mul_cancel₀ _ hx.ne'
  change _ * x < _
  have hi' : η * x * log c = 1200000 * log c := by rw [hm]
  linarith only [H',hi']

#print axioms sharp_scale
#print axioms inverted
end ABCHeight
