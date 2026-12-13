import BrightFlow

/-!
# Entropy moments of a uniform coordinate
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

namespace Flow
variable (f : Flow)

def L (x : ℝ) : ℝ := -log (f.z x)

lemma L_pos (x : ℝ) : 0 < f.L x := neg_pos.mpr (log_neg (f.pos x) (f.lt x))

lemma deriv_L (x : ℝ) : HasDerivAt f.L (-(f.p x / f.z x)) x :=
  ((f.deriv x).log (f.pos x).ne').neg

lemma cont_L : Continuous f.L := (f.continuous.log fun x => (f.pos x).ne').neg

lemma top_L : Tendsto f.L atTop (𝓝 0) := by
  simpa only [L, log_one, neg_zero] using! (f.top.log one_ne_zero).neg

lemma bot_F_L : Tendsto (fun x => f.z x * f.L x) atBot (𝓝 0) := by
  have hh := Real.continuous_mul_log.continuousAt.tendsto.comp f.bot
  simpa only [Function.comp_def, L, mul_neg, zero_mul, neg_zero] using hh.neg

lemma bot_F_L_sq : Tendsto (fun x => f.z x * f.L x ^ 2) atBot (𝓝 0) := by
  have hh := Real.continuous_mul_log.continuousAt.tendsto.comp f.bot.sqrt
  have he (x : ℝ) : f.z x * f.L x ^ 2 = 4 * (√(f.z x) * log (√(f.z x))) ^ 2 := by
    rw [mul_pow, sq_sqrt (f.pos x).le, log_sqrt (f.pos x).le]
    unfold L
    ring
  simp_rw [he]
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, zero_pow (by decide : 2 ≠ 0),
    mul_zero] using (hh.pow 2).const_mul 4

def prim (x : ℝ) : ℝ := f.z x + f.z x * f.L x

def prim₂ (x : ℝ) : ℝ := 2 * f.prim x + f.z x * f.L x ^ 2

lemma deriv_prim (x : ℝ) : HasDerivAt f.prim (f.p x * f.L x) x := by
  convert (f.deriv x).add ((f.deriv x).mul (f.deriv_L x)) using 1
  · rfl
  have h := (f.pos x).ne'
  field_simp
  ring

lemma deriv_prim₂ (x : ℝ) : HasDerivAt f.prim₂ (f.p x * f.L x ^ 2) x := by
  convert ((f.deriv_prim x).const_mul 2).add
    ((f.deriv x).mul ((f.deriv_L x).pow 2)) using 1
  · ext t; simp [prim₂]
  norm_num [Pi.pow_apply]
  have h := (f.pos x).ne'
  field_simp
  ring

lemma bot_prim : Tendsto f.prim atBot (𝓝 0) := by
  simpa only [zero_add] using! f.bot.add f.bot_F_L

lemma top_prim : Tendsto f.prim atTop (𝓝 1) := by
  simpa only [mul_zero, add_zero] using! f.top.add (f.top.mul f.top_L)

lemma moment_one :
    Integrable (fun x => f.p x * f.L x) ∧ (∫ x, f.p x * f.L x) = 1 := by
  have hh := Logistic.full_integrable (f := fun x => f.p x * f.L x) f.deriv_prim
    (f.cont.mul f.cont_L) (fun x => (mul_pos (f.speed x) (f.L_pos x)).le) f.bot_prim f.top_prim
  simpa only [sub_zero] using hh

lemma moment_two :
    Integrable (fun x => f.p x * f.L x ^ 2) ∧ (∫ x, f.p x * f.L x ^ 2) = 2 := by
  have hl : Tendsto f.prim₂ atBot (𝓝 0) := by
    simpa only [mul_zero, zero_add] using! (f.bot_prim.const_mul 2).add f.bot_F_L_sq
  have hr : Tendsto f.prim₂ atTop (𝓝 2) := by
    simpa only [mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using!
      (f.top_prim.const_mul 2).add (f.top.mul (f.top_L.pow 2))
  have hh := Logistic.full_integrable (f := fun x => f.p x * f.L x ^ 2) f.deriv_prim₂
    (f.cont.mul (f.cont_L.pow 2)) (fun x => mul_nonneg (f.speed x).le (sq_nonneg _)) hl hr
  simpa only [sub_zero] using hh


def R (x : ℝ) : ℝ := -log (1 - f.z x)

lemma R_pos (x : ℝ) : 0 < f.R x :=
  neg_pos.mpr (log_neg (sub_pos.mpr (f.lt x)) (sub_lt_self _ (f.pos x)))

lemma deriv_R (x : ℝ) : HasDerivAt f.R (f.p x / (1 - f.z x)) x := by
  simpa only [neg_div, neg_neg] using!
    (((f.deriv x).const_sub 1).log (sub_pos.mpr (f.lt x)).ne').neg

lemma cont_R : Continuous f.R :=
  (Continuous.log (continuous_const.sub f.continuous)
    fun x => (sub_pos.mpr (f.lt x)).ne').neg

lemma bot_R : Tendsto f.R atBot (𝓝 0) := by
  simpa only [sub_zero, log_one, neg_zero] using!
    ((f.bot.const_sub 1).log (by norm_num)).neg

lemma moment_right :
    Integrable (fun x => f.p x * f.R x) ∧ (∫ x, f.p x * f.R x) = 1 := by
  have hi := f.reflected.moment_one
  have ht := integral_neg_eq_self (fun x => f.reflected.p x * f.reflected.L x)
    MeasureTheory.volume
  rw [hi.2] at ht
  exact by simpa only [reflected, R, L, neg_neg] using And.intro hi.1.comp_neg ht

lemma moment_right_sq : Integrable (fun x => f.p x * f.R x ^ 2) := by
  simpa only [reflected, R, L, neg_neg] using f.reflected.moment_two.1.comp_neg

structure Stat (u : ℝ → ℝ) : Prop where
  measurable : Measurable u
  square : Integrable (fun x => f.p x * u x ^ 2)

lemma stat_L : f.Stat f.L := ⟨f.cont_L.measurable, f.moment_two.1⟩
lemma stat_R : f.Stat f.R := ⟨f.cont_R.measurable, f.moment_right_sq⟩

lemma stat_const (c : ℝ) : f.Stat (fun _ => c) :=
  ⟨measurable_const, f.density.integrable.mul_const (c ^ 2)⟩

variable {f} {u v : ℝ → ℝ}

lemma Stat.mono (h : f.Stat u) (hv : Measurable v) (hle : ∀ t, |v t| ≤ u t) :
    f.Stat v := by
  refine ⟨hv, h.square.mono' ((f.cont.measurable.mul (hv.pow_const 2)).aestronglyMeasurable) ?_⟩
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (f.speed x).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hle x).trans (le_abs_self _))) (f.speed x).le

lemma Stat.scale (h : f.Stat u) (a : ℝ) : f.Stat (fun t => a * u t) := by
  refine ⟨measurable_const.mul h.measurable, ?_⟩
  have he (t : ℝ) : f.p t * (a * u t) ^ 2 = a ^ 2 * (f.p t * u t ^ 2) := by ring
  simp_rw [he]
  exact h.square.const_mul _

lemma Stat.add (hu : f.Stat u) (hv : f.Stat v) : f.Stat (fun t => u t + v t) := by
  have hm := hu.measurable.add hv.measurable
  refine ⟨hm, ((hu.square.add hv.square).const_mul 2).mono'
    (f.cont.measurable.mul (hm.pow_const 2)).aestronglyMeasurable ?_⟩
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg (f.speed x).le (sq_nonneg _))]
  linarith [mul_nonneg (f.speed x).le (sq_nonneg (u x - v x))]

lemma Stat.sub (hu : f.Stat u) (hv : f.Stat v) : f.Stat (fun t => u t - v t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hu.add (hv.scale (-1))

lemma Stat.integrable (hu : f.Stat u) : Integrable (fun t => f.p t * u t) := by
  apply (hu.square.add f.density.integrable).mono'
    (f.cont.measurable.mul hu.measurable).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (f.speed x)]
  have he : |u x| ≤ u x ^ 2 + 1 := by
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u x + 1)], by nlinarith [sq_nonneg (u x - 1)]⟩
  linarith [mul_le_mul_of_nonneg_left he (f.speed x).le]

lemma Stat.centered (hu : f.Stat u) {a : ℝ} (he : (∫ t, f.p t * u t) = a) :
    Centered f.p (fun t => u t - a) := by
  have hh := hu.sub (f.stat_const a)
  refine ⟨hh.measurable, hh.integrable, hh.square, ?_⟩
  simp_rw [mul_sub]
  rw [integral_sub hu.integrable (f.density.integrable.mul_const a),
    integral_mul_const, f.density.mass, he, one_mul, sub_self]

lemma stat_bounded (f g : Flow) (hc : ContinuousOn u (Icc (0 : ℝ) 1)) :
    f.Stat (fun x => u (g.z x)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hh : Continuous (u ∘ g.z) := hc.comp_continuous g.continuous g.mem
  refine (f.stat_const C).mono hh.measurable ?_
  intro t
  simpa only [Real.norm_eq_abs] using hC (g.z t) (g.mem t)

lemma integral (f : Flow) (hc : Continuous u) :
    (∫ x, f.p x * u (f.z x)) = ∫ y in (0 : ℝ)..1, u y := by
  let G (t : ℝ) := ∫ y in (0 : ℝ)..t, u y
  have hd (t : ℝ) : HasDerivAt G (u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he (x : ℝ) : HasDerivAt (G ∘ f.z) (f.p x * u (f.z x)) x := by
    rw [mul_comm]
    exact (hd (f.z x)).comp x (f.deriv x)
  have hh := integral_of_hasDerivAt_of_tendsto
    (f' := fun x => f.p x * u (f.z x)) he
    (stat_bounded f f hc.continuousOn).integrable
    ((hd 0).continuousAt.tendsto.comp f.bot)
    ((hd 1).continuousAt.tendsto.comp f.top)
  simpa only [G, intervalIntegral.integral_same, sub_zero] using hh

end Flow

end BrightABC.Quantile
