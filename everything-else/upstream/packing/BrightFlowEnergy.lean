import BrightFlowMoments
import BrightProjection

/-!
# Energy identities for the centered half-line embedding
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

namespace Flow

variable (f : Flow)

def Envelope (c : ℝ) : Prop := ∀ t, f.z t * (1 - f.z t) ≤ c * f.p t

lemma left_tail (x : ℝ) :
    IntegrableOn (fun t => f.p t / (1 - f.z t)) (Iio x) ∧
    (∫ t in Iio x, f.p t / (1 - f.z t)) = f.R x := by
  have hi := Logistic.left_integrable
    (f := fun t => f.p t / (1 - f.z t)) f.deriv_R
    (f.cont.div (continuous_const.sub f.continuous) fun t => (sub_pos.mpr (f.lt t)).ne')
    (fun t => div_nonneg (f.speed t).le (sub_pos.mpr (f.lt t)).le) f.bot_R x
  refine ⟨(integrableOn_Iic_iff_integrableOn_Iio).mp hi, ?_⟩
  rw [← integral_Iic_eq_integral_Iio,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => f.deriv_R t) hi f.bot_R, sub_zero]

lemma right_tail (x : ℝ) :
    IntegrableOn (fun t => f.p t / f.z t) (Ici x) ∧
    (∫ t in Ici x, f.p t / f.z t) = f.L x := by
  have hd (t : ℝ) : HasDerivAt (fun t => -f.L t) (f.p t / f.z t) t := by
    simpa only [neg_neg] using! (f.deriv_L t).neg
  have hl : Tendsto (fun t => -f.L t) atTop (𝓝 0) := by simpa using f.top_L.neg
  have hi : IntegrableOn (fun t => f.p t / f.z t) (Ioi x) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t)
      (fun t _ => div_nonneg (f.speed t).le (f.pos t).le) hl
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hi, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t _ => hd t) (fun t _ => div_nonneg (f.speed t).le (f.pos t).le) hl,
    zero_sub, neg_neg]

lemma phi_joint :
    Measurable (fun u : ℝ × ℝ => phi f.z u.1 u.2) :=
  (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    measurable_const measurable_const).sub (f.continuous.measurable.comp measurable_snd)

lemma phi_meas (x : ℝ) : Measurable (phi f.z x) :=
  f.phi_joint.comp (measurable_const.prodMk measurable_id)

variable {f} {c : ℝ}

lemma Envelope.tail (h : f.Envelope c) (x : ℝ) :
    MemLp (phi f.z x) 2 ∧ |kernel f.z x x| ≤ c * (f.R x + f.L x) := by
  let a := fun t => f.p t / (1 - f.z t)
  let b := fun t => f.p t / f.z t
  let U := fun t => c * ((Iio x).indicator a t + (Ici x).indicator b t)
  have ha : Integrable ((Iio x).indicator a) :=
    (integrable_indicator_iff measurableSet_Iio).mpr (f.left_tail x).1
  have hb : Integrable ((Ici x).indicator b) :=
    (integrable_indicator_iff measurableSet_Ici).mpr (f.right_tail x).1
  have hi : Integrable U := (ha.add hb).const_mul c
  have hh (t : ℝ) : phi f.z x t ^ 2 ≤ U t := by
    by_cases ht : x ≤ t
    · simp [U, Set.indicator, phi, b, ht, not_lt.mpr ht]
      rw [← mul_div_assoc, le_div_iff₀ (f.pos t)]
      apply le_trans _ (h t)
      rw [mul_comm _ (f.z t)]
      apply mul_le_mul_of_nonneg_left _ (f.pos t).le
      nlinarith [f.lt t, f.pos t]
    simp [U, Set.indicator, phi, a, ht, lt_of_not_ge ht]
    rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr (f.lt t))]
    apply le_trans _ (h t)
    apply mul_le_mul_of_nonneg_right _ (sub_pos.mpr (f.lt t)).le
    nlinarith [f.lt t, f.pos t]
  have hsq : Integrable (fun t => phi f.z x t ^ 2) := by
    apply hi.mono' ((f.phi_meas x).pow_const 2).aestronglyMeasurable
    filter_upwards with t
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (phi f.z x t))] using hh t
  refine ⟨(memLp_two_iff_integrable_sq (f.phi_meas x).aestronglyMeasurable).mpr hsq, ?_⟩
  unfold kernel
  simp_rw [← sq]
  rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  refine (integral_mono hsq hi hh).trans_eq ?_
  unfold U
  rw [integral_const_mul, integral_add ha hb, integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ici]
  unfold a b
  rw [(f.left_tail x).2, (f.right_tail x).2]

lemma Envelope.stat (h : f.Envelope c) : f.Stat (fun x => kernel f.z x x) := by
  have hm : Measurable (fun x => kernel f.z x x) :=
    (f.phi_joint.mul f.phi_joint).stronglyMeasurable.integral_prod_right'.measurable
  exact ((f.stat_R.add f.stat_L).scale c).mono hm fun x => (h.tail x).2

lemma Envelope.joint (h : f.Envelope c) :
    Integrable (Function.uncurry (fun x t => f.p x * (phi f.z x t * phi f.z x t)))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hm := (f.cont.measurable.comp measurable_fst).mul (f.phi_joint.mul f.phi_joint)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with x
    have hh := (h.tail x).1
    exact (hh.integrable_mul hh).const_mul (f.p x)
  have he (x t : ℝ) :
      ‖f.p x * (phi f.z x t * phi f.z x t)‖ =
      f.p x * (phi f.z x t * phi f.z x t) := by
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg
      (mul_nonneg (f.speed _).le (mul_self_nonneg _)))
  change Integrable (fun x => ∫ t, ‖f.p x * (phi f.z x t * phi f.z x t)‖)
  simp_rw [he, integral_const_mul]
  exact h.stat.integrable

lemma cdf (f : Flow) (t : ℝ) :
    (∫ x in Iic t, f.p x) = f.z t := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => f.deriv x)
    f.density.integrable.integrableOn f.bot, sub_zero]

lemma scalar_variance (f : Flow) (t : ℝ) :
    (∫ x, f.p x * (phi f.z x t * phi f.z x t)) = f.z t * (1 - f.z t) := by
  have hi := f.density.integrable
  have ha := hi.indicator (measurableSet_Iic (a := t))
  have he (x : ℝ) : f.p x * (phi f.z x t * phi f.z x t) =
      (Iic t).indicator f.p x * (1 - 2 * f.z t) + f.p x * f.z t ^ 2 := by
    by_cases h : x ≤ t <;> simp only [phi, Set.indicator, mem_Iic, h, ↓reduceIte] <;> ring
  simp_rw [he]
  rw [integral_add (ha.mul_const _) (hi.mul_const _), integral_mul_const,
    integral_mul_const, integral_indicator measurableSet_Iic, f.cdf, f.density.mass]
  ring

theorem Envelope.mean (h : f.Envelope c) :
    (∫ x, f.p x * kernel f.z x x) = ∫ t, f.z t * (1 - f.z t) := by
  unfold kernel
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap h.joint]
  simp_rw [f.scalar_variance]

theorem Envelope.centered (h : f.Envelope c) :
    Centered f.p (fun x => kernel f.z x x - ∫ t, f.z t * (1 - f.z t)) :=
  h.stat.centered h.mean

end Flow

end BrightABC.Quantile
