import BrightLogisticCalculus

/-!
# Entropy and second moments of the logistic law

The random variable -log F has an exponential distribution.
Here the first two moments are computed by elementary primitives.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Logistic

def L (x : ℝ) : ℝ := -log (F x)

lemma L_pos (x : ℝ) : 0 < L x := neg_pos.mpr (log_neg (F_pos x) (F_lt x))

lemma deriv_L (x : ℝ) : HasDerivAt L (-(p x / F x)) x :=
  ((deriv_F x).log (F_pos x).ne').neg

lemma cont_L : Continuous L := (cont_F.log fun x => (F_pos x).ne').neg

lemma top_L : Tendsto L atTop (𝓝 0) := by
  simpa only [L, log_one, neg_zero] using! (top_F.log one_ne_zero).neg

lemma bot_F_L : Tendsto (fun x => F x * L x) atBot (𝓝 0) := by
  have hh := Real.continuous_mul_log.continuousAt.tendsto.comp bot_F
  simpa only [Function.comp_def, L, mul_neg, zero_mul, neg_zero] using hh.neg

lemma bot_F_L_sq : Tendsto (fun x => F x * L x ^ 2) atBot (𝓝 0) := by
  have hh := Real.continuous_mul_log.continuousAt.tendsto.comp bot_F.sqrt
  have he (x : ℝ) : F x * L x ^ 2 = 4 * (√(F x) * log (√(F x))) ^ 2 := by
    rw [mul_pow, sq_sqrt (F_pos x).le, log_sqrt (F_pos x).le]
    unfold L
    ring
  simp_rw [he]
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    mul_zero] using (hh.pow 2).const_mul 4

def prim (x : ℝ) : ℝ := F x + F x * L x

def prim₂ (x : ℝ) : ℝ := 2 * prim x + F x * L x ^ 2

lemma deriv_prim (x : ℝ) : HasDerivAt prim (p x * L x) x := by
  convert (deriv_F x).add ((deriv_F x).mul (deriv_L x)) using 1
  · rfl
  have h := (F_pos x).ne'
  field_simp
  ring

lemma deriv_prim₂ (x : ℝ) : HasDerivAt prim₂ (p x * L x ^ 2) x := by
  convert ((deriv_prim x).const_mul 2).add
    ((deriv_F x).mul ((deriv_L x).pow 2)) using 1
  · ext t; simp [prim₂]
  norm_num [Pi.pow_apply]
  have h := (F_pos x).ne'
  field_simp
  ring

lemma bot_prim : Tendsto prim atBot (𝓝 0) := by
  simpa only [zero_add] using! bot_F.add bot_F_L

lemma top_prim : Tendsto prim atTop (𝓝 1) := by
  simpa only [mul_zero, add_zero] using! top_F.add (top_F.mul top_L)

lemma moment_one :
    Integrable (fun x => p x * L x) ∧ (∫ x, p x * L x) = 1 := by
  have hh := full_integrable (f := fun x => p x * L x) deriv_prim
    (cont_p.mul cont_L) (fun x => (mul_pos (p_pos x) (L_pos x)).le) bot_prim top_prim
  simpa only [sub_zero] using hh

lemma moment_two :
    Integrable (fun x => p x * L x ^ 2) ∧ (∫ x, p x * L x ^ 2) = 2 := by
  have hl : Tendsto prim₂ atBot (𝓝 0) := by
    simpa only [mul_zero, zero_add] using! (bot_prim.const_mul 2).add bot_F_L_sq
  have hr : Tendsto prim₂ atTop (𝓝 2) := by
    simpa only [mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using!
      (top_prim.const_mul 2).add (top_F.mul (top_L.pow 2))
  have hh := full_integrable (f := fun x => p x * L x ^ 2) deriv_prim₂
    (cont_p.mul (cont_L.pow 2)) (fun x => mul_nonneg (p_pos x).le (sq_nonneg _)) hl hr
  simpa only [sub_zero] using hh

def dev (x : ℝ) : ℝ := L x + L (-x) - 2

lemma cont_dev : Continuous dev :=
  (cont_L.add (cont_L.comp continuous_neg)).sub continuous_const

lemma dev_info (x : ℝ) : -log (p x) - 2 = dev x := by
  unfold dev p L
  rw [F_reflect, log_mul (F_pos x).ne' (sub_pos.mpr (F_lt x)).ne']
  ring

lemma dev_first : Integrable (fun x => p x * dev x) ∧ (∫ x, p x * dev x) = 0 := by
  let f := fun x => p x * L x
  have hf : Integrable f := moment_one.1
  have hh (x : ℝ) : p x * dev x = (f x + f (-x)) - p x * 2 := by
    unfold dev f
    rw [p_reflect]
    ring
  have hi : Integrable (fun x => f x + f (-x)) := hf.add hf.comp_neg
  simp_rw [hh]
  refine ⟨hi.sub (density.integrable.mul_const 2), ?_⟩
  rw [integral_sub hi (density.integrable.mul_const 2), integral_add hf hf.comp_neg,
    integral_neg_eq_self, integral_mul_const, density.mass]
  unfold f
  rw [moment_one.2]
  norm_num

lemma dev_second : Integrable (fun x => p x * dev x ^ 2) := by
  let f := fun x => p x * L x ^ 2
  have hf : Integrable f := moment_two.1
  have hu : Integrable (fun x => 3 * (f x + f (-x) + p x * 4)) :=
    ((hf.add hf.comp_neg).add (density.integrable.mul_const 4)).const_mul 3
  apply hu.mono' (cont_p.mul (cont_dev.pow 2)).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (p_pos x).le (sq_nonneg _))]
  unfold f dev
  rw [p_reflect, show 3 * (p x * L x ^ 2 + p x * L (-x) ^ 2 + p x * 4) =
      p x * (3 * (L x ^ 2 + L (-x) ^ 2 + 4)) by ring]
  apply mul_le_mul_of_nonneg_left _ (p_pos x).le
  nlinarith [sq_nonneg (L x - L (-x)), sq_nonneg (L x + 2), sq_nonneg (L (-x) + 2)]

theorem centered : Centered p dev :=
  ⟨cont_dev.measurable, dev_first.1, dev_second, dev_first.2⟩

theorem information : Centered p (fun x => -log (p x) - 2) := by
  simp_rw [dev_info]
  exact centered

end BrightABC.Logistic
