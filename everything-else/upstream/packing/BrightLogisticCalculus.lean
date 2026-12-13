import BrightBessel

/-!
# The logistic distribution

Throughout, F(x) = exp(x)/(1+exp(x)). With this scale the mean
distance of two independent samples is 2 and the entropy is 2.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Logistic

/-- Left half of the fundamental theorem for nonnegative derivatives. -/
lemma left_integrable {g f : ℝ → ℝ} {a : ℝ} (hd : ∀ x, HasDerivAt g (f x) x)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (hl : Tendsto g atBot (𝓝 a)) (b : ℝ) :
    IntegrableOn f (Iic b) := by
  refine integrableOn_Iic_of_intervalIntegral_norm_tendsto
    (a := fun x : ℝ => x) (g b - a) b (fun x => hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (tendsto_id (α := ℝ)) ?_
  have hi (x : ℝ) : (∫ t in x..b, ‖f t‖) = g b - g x := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)
  simp_rw [hi]
  exact tendsto_const_nhds.sub hl

lemma full_integrable {g f : ℝ → ℝ} {a b : ℝ} (hd : ∀ x, HasDerivAt g (f x) x)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hl : Tendsto g atBot (𝓝 a)) (hr : Tendsto g atTop (𝓝 b)) :
    Integrable f ∧ (∫ x, f x) = b - a := by
  have hh : IntegrableOn f (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => hn x) hr
  have hi : Integrable f := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using
      (left_integrable hd hc hn hl 0).union hh
  exact ⟨hi, integral_of_hasDerivAt_of_tendsto hd hi hl hr⟩

def F (x : ℝ) : ℝ := exp x / (1 + exp x)

def p (x : ℝ) : ℝ := F x * (1 - F x)

lemma F_pos (x : ℝ) : 0 < F x := by unfold F; positivity

lemma F_lt (x : ℝ) : F x < 1 := by
  unfold F
  rw [div_lt_one (by positivity)]
  linarith

lemma p_pos (x : ℝ) : 0 < p x := mul_pos (F_pos _) (sub_pos.mpr (F_lt _))

lemma F_reflect (x : ℝ) : F (-x) = 1 - F x := by
  unfold F
  rw [exp_neg]
  field_simp
  ring

lemma p_reflect (x : ℝ) : p (-x) = p x := by
  unfold p
  rw [F_reflect]
  ring

lemma deriv_F (x : ℝ) : HasDerivAt F (p x) x := by
  have h := (Real.hasDerivAt_exp x).div
    ((hasDerivAt_const x (1 : ℝ)).add (Real.hasDerivAt_exp x)) (by simp; positivity)
  convert h using 1
  · rfl
  simp only [p, F, Pi.add_apply]
  field_simp
  ring

lemma cont_F : Continuous F := continuous_iff_continuousAt.mpr fun x =>
  (deriv_F x).continuousAt

lemma cont_p : Continuous p := cont_F.mul (continuous_const.sub cont_F)

lemma bot_F : Tendsto F atBot (𝓝 0) := by
  have h := tendsto_exp_atBot
  simpa only [F, add_zero, div_one] using! h.div (tendsto_const_nhds.add h)
    (show (1 : ℝ) + 0 ≠ 0 by norm_num)

lemma top_F : Tendsto F atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => F (-x)) atTop (𝓝 0) :=
    bot_F.comp tendsto_neg_atTop_atBot
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simpa only [F_reflect, sub_sub_cancel, sub_zero] using hh

theorem density : Density p := by
  have h := full_integrable deriv_F cont_p (fun x => (p_pos x).le) bot_F top_F
  exact ⟨cont_p.measurable, fun x => (p_pos x).le, h.1, by simpa using h.2⟩

end BrightABC.Logistic
