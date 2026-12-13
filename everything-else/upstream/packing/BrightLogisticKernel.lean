import BrightLogisticMoments

/-!
# Norm of the half-line embedding for the logistic law

The squared norm is exactly minus the logarithm of the density
minus one. Thus the entropy test and the total-energy test agree.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Logistic

def left (t : ℝ) : ℝ := -log (1 - F t) - F t
def right (t : ℝ) : ℝ := (1 - F t) - L t

lemma deriv_left (t : ℝ) : HasDerivAt left (F t ^ 2) t := by
  have hn := (sub_pos.mpr (F_lt t)).ne'
  convert ((((hasDerivAt_const t (1 : ℝ)).sub (deriv_F t)).log hn).neg).sub
    (deriv_F t) using 1
  · rfl
  simp only [p, Pi.sub_apply]
  field_simp
  ring

lemma deriv_right (t : ℝ) : HasDerivAt right ((1 - F t) ^ 2) t := by
  convert ((hasDerivAt_const t (1 : ℝ)).sub (deriv_F t)).sub (deriv_L t) using 1
  · rfl
  have hn := (F_pos t).ne'
  unfold p
  field_simp
  ring

lemma bot_left : Tendsto left atBot (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub bot_F
  simpa only [sub_zero, log_one, neg_zero] using!
    ((h.log (by norm_num)).neg.sub bot_F)

lemma top_right : Tendsto right atTop (𝓝 0) := by
  simpa only [sub_self] using! ((tendsto_const_nhds (x := (1 : ℝ))).sub top_F).sub top_L

lemma sq_left (x : ℝ) :
    IntegrableOn (fun t => F t ^ 2) (Iio x) ∧ (∫ t in Iio x, F t ^ 2) = left x := by
  have hi := left_integrable (f := fun t => F t ^ 2) deriv_left
    (cont_F.pow 2) (fun _ => sq_nonneg _) bot_left x
  refine ⟨(integrableOn_Iic_iff_integrableOn_Iio).mp hi, ?_⟩
  rw [← integral_Iic_eq_integral_Iio,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => deriv_left t) hi bot_left, sub_zero]

lemma sq_right (x : ℝ) :
    IntegrableOn (fun t => (1 - F t) ^ 2) (Ici x) ∧
      (∫ t in Ici x, (1 - F t) ^ 2) = -right x := by
  have hi : IntegrableOn (fun t => (1 - F t) ^ 2) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => deriv_right t)
      (fun t _ => sq_nonneg _) top_right
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hi, ?_⟩
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => deriv_right t)
      (fun t _ => sq_nonneg _) top_right, zero_sub]

lemma half_line (x : ℝ) :
    MemLp (phi F x) 2 ∧ kernel F x x = dev x + 1 := by
  let a := fun t => F t ^ 2
  let b := fun t => (1 - F t) ^ 2
  have ha : IntegrableOn a (Iio x) := (sq_left x).1
  have hb : IntegrableOn b (Ici x) := (sq_right x).1
  have ha' : Integrable ((Iio x).indicator a) :=
    (integrable_indicator_iff measurableSet_Iio).mpr ha
  have hb' : Integrable ((Ici x).indicator b) :=
    (integrable_indicator_iff measurableSet_Ici).mpr hb
  have he : (fun t => phi F x t ^ 2) =
      fun t => (Iio x).indicator a t + (Ici x).indicator b t := by
    funext t
    by_cases h : x ≤ t
    · simp [Set.indicator, phi, b, h, not_lt.mpr h]
    simp [Set.indicator, phi, a, h, lt_of_not_ge h]
  constructor
  · have hm : Measurable (phi F x) := by
      exact (Measurable.ite (measurableSet_Ici (a := x)) measurable_const
        measurable_const).sub cont_F.measurable
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable, he]
    exact ha'.add hb'
  unfold kernel
  simp_rw [← sq]
  rw [he, integral_add ha' hb', integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici]
  unfold a b
  rw [(sq_left x).2, (sq_right x).2]
  unfold left right dev L
  rw [F_reflect]
  ring

theorem energy_test : Centered p (fun x => kernel F x x - 1) := by
  simp_rw [fun x => (half_line x).2, add_sub_cancel_right]
  exact centered

end BrightABC.Logistic
