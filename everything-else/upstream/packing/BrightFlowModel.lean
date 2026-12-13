import BrightFlowEnergy

/-!
# A tilted probability law on a varying quantile scale
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

structure Model where
  D : ℝ → ℝ
  W : ℝ → ℝ
  C : ℝ → ℝ
  dcont : Continuous D
  wcont : Continuous W
  ccont : Continuous C
  dpos : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ D t
  wpos : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ W t ∧ W t ≤ 2
  csmall : ∀ t ∈ Icc (0 : ℝ) 1, |C t| ≤ 1 / 2
  hD : ∀ t, HasDerivAt (fun t => t + t * (1 - t) * C t) (D t) t

namespace Model

variable (m : Model)

def P (t : ℝ) := t + t * (1 - t) * m.C t
def B (t : ℝ) := (1 + (1 - t) * m.C t) * (1 - t * m.C t)
def V (t : ℝ) := t * (1 - t) * m.W t

lemma P_cont : Continuous m.P := by unfold P; have := m.ccont; fun_prop
lemma B_cont : Continuous m.B := by unfold B; have := m.ccont; fun_prop
lemma V_cont : Continuous m.V := by unfold V; have := m.wcont; fun_prop

lemma variance (t : ℝ) : m.P t * (1 - m.P t) = t * (1-t) * m.B t := by
  unfold P B
  ring

lemma B_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < m.B t ∧ m.B t ≤ 3 := by
  have hl : |(1-t) * m.C t| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])).trans (m.csmall t ht)
  have hr : |t * m.C t| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (m.csmall t ht)
  have hp := abs_le.mp hl
  have hq := abs_le.mp hr
  unfold B
  refine ⟨mul_pos (by linarith) (by linarith), ?_⟩
  apply le_trans (b := ((3 : ℝ)/2) * (3/2))
  · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
  norm_num

lemma P_inside {t : ℝ} (h : 0 < t) (h' : t < 1) : 0 < m.P t ∧ m.P t < 1 := by
  have hh : 0 < m.P t * (1 - m.P t) := by
    rw [m.variance]
    exact mul_pos (mul_pos h (sub_pos.mpr h')) (m.B_bounds ⟨h.le, h'.le⟩).1
  rcases mul_pos_iff.mp hh with h | h
  · exact ⟨h.1, by linarith [h.2]⟩
  linarith [h.1, h.2]

def law (f : Flow) : Flow where
  z x := m.P (f.z x)
  p x := f.p x * m.D (f.z x)
  pos x := (m.P_inside (f.pos x) (f.lt x)).1
  lt x := (m.P_inside (f.pos x) (f.lt x)).2
  bot := by
    have hh := (m.P_cont.continuousAt.tendsto.comp f.bot)
    simpa [Function.comp_def, P] using! hh
  top := by
    have hh := (m.P_cont.continuousAt.tendsto.comp f.top)
    simpa [Function.comp_def, P] using! hh
  deriv x := by
    rw [mul_comm]
    exact (m.hD _).comp x (f.deriv x)
  speed x := mul_pos (f.speed _) (by linarith [m.dpos _ (f.mem x)])
  cont := f.cont.mul (m.dcont.comp f.continuous)

def Follows (f : Flow) : Prop := ∀ x, f.p x = m.V (f.z x)

lemma exists_follows : ∃ f, m.Follows f :=
  exists_flow m.wcont fun t ht => ⟨by linarith [(m.wpos t ht).1], (m.wpos t ht).2⟩

variable {m} {f : Flow}

lemma Follows.envelope (h : m.Follows f) : (m.law f).Envelope 12 := by
  intro t
  change m.P (f.z t) * (1 - m.P (f.z t)) ≤ 12 * (f.p t * m.D (f.z t))
  rw [m.variance, h]
  have hw : 1/4 ≤ m.W (f.z t) * m.D (f.z t) := by
    have hi := mul_le_mul (m.wpos _ (f.mem t)).1 (m.dpos _ (f.mem t))
      (by norm_num) (by linarith [(m.wpos _ (f.mem t)).1])
    linarith
  have hm : m.B (f.z t) ≤ 12 * (m.W (f.z t) * m.D (f.z t)) := by
    linarith [(m.B_bounds (f.mem t)).2]
  unfold V
  linarith [mul_le_mul_of_nonneg_left hm
    (mul_nonneg (f.pos t).le (sub_nonneg.mpr (f.lt t).le))]

def corr (m : Model) (t : ℝ) :=
  log (m.B t) - log (m.W t) - log (m.D t)

def entropy (m : Model) (f : Flow) : ℝ :=
  2 + ∫ x, (m.law f).p x * m.corr (f.z x)

def avgEnergy (m : Model) (f : Flow) : ℝ :=
  ∫ x, (m.law f).z x * (1 - (m.law f).z x)

lemma corr_cont (m : Model) : ContinuousOn m.corr (Icc (0 : ℝ) 1) :=
  ((m.B_cont.continuousOn.log (fun _ h => (m.B_bounds h).1.ne')).sub
    (m.wcont.continuousOn.log (fun t h => by linarith [(m.wpos t h).1]))).sub
    (m.dcont.continuousOn.log (fun t h => by linarith [m.dpos t h]))

lemma Follows.info (h : m.Follows f) (x : ℝ) :
    -log ((m.law f).p x) =
      (m.law f).L x + (m.law f).R x + m.corr (f.z x) := by
  let g := m.law f
  have hh : log ((m.law f).z x * (1 - (m.law f).z x)) =
      log (f.z x * (1-f.z x)) + log (m.B (f.z x)) := by
    change log (m.P (f.z x) * (1 - m.P (f.z x))) = _
    rw [m.variance, log_mul (mul_pos (f.pos x) (sub_pos.mpr (f.lt x))).ne'
      (m.B_bounds (f.mem x)).1.ne']
  rw [log_mul (g.pos x).ne' (sub_pos.mpr (g.lt x)).ne'] at hh
  have hd : (m.law f).p x = (f.z x * (1 - f.z x)) * m.W (f.z x) * m.D (f.z x) := by
    change f.p x * m.D (f.z x) = _
    rw [h]; rfl
  have hv : 0 < m.W (f.z x) := by linarith [(m.wpos _ (f.mem x)).1]
  have hd' : 0 < m.D (f.z x) := by linarith [m.dpos _ (f.mem x)]
  have hu := mul_pos (f.pos x) (sub_pos.mpr (f.lt x))
  rw [hd, log_mul (mul_pos hu hv).ne' hd'.ne', log_mul hu.ne' hv.ne']
  unfold corr Flow.L Flow.R
  linarith

theorem Follows.information (h : m.Follows f) :
    Centered (m.law f).p (fun x => -log ((m.law f).p x) - m.entropy f) := by
  let g := m.law f
  have hs := Flow.stat_bounded g f m.corr_cont
  have hh := g.stat_L.add g.stat_R
  simp_rw [h.info]
  apply (hh.add hs).centered
  have hi (x : ℝ) : g.p x * ((g.L x + g.R x) + m.corr (f.z x)) =
      g.p x * (g.L x + g.R x) + g.p x * m.corr (f.z x) := mul_add _ _ _
  simp_rw [hi]
  rw [integral_add hh.integrable hs.integrable]
  have he : (∫ x, g.p x * (g.L x + g.R x)) = 2 := by
    simp_rw [mul_add]
    rw [integral_add g.moment_one.1 g.moment_right.1, g.moment_one.2, g.moment_right.2]
    norm_num
  rw [he]
  rfl

theorem entropy_lower {U : ℝ → ℝ} (m : Model) (f : Flow)
    (hu : Continuous U) (hl : ∀ t ∈ Icc (0 : ℝ) 1, U t ≤ m.D t * m.corr t) :
    2 + (∫ t in (0 : ℝ)..1, U t) ≤ m.entropy f := by
  rw [← f.integral hu, entropy]
  apply add_le_add_right
  refine integral_mono (Flow.stat_bounded f f hu.continuousOn).integrable
      (Flow.stat_bounded (m.law f) f m.corr_cont).integrable ?_
  intro x
  change f.p x * U (f.z x) ≤ f.p x * m.D (f.z x) * m.corr (f.z x)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl _ (f.mem x)) (f.speed _).le

theorem Follows.energy_upper {U : ℝ → ℝ} (h : m.Follows f)
    (hu : Continuous U) (hl : ∀ t ∈ Icc (0 : ℝ) 1, m.B t ≤ m.W t * U t) :
    m.avgEnergy f ≤ ∫ t in (0 : ℝ)..1, U t := by
  let g := m.law f
  have hi : Integrable (fun x => g.z x * (1 - g.z x)) := by
    refine (g.density.integrable.const_mul 12).mono'
      (g.continuous.mul (continuous_const.sub g.continuous)).aestronglyMeasurable ?_
    filter_upwards with x
    change ‖g.z x * (1 - g.z x)‖ ≤ 12 * g.p x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_pos (g.pos x) (sub_pos.mpr (g.lt x))).le]
    exact h.envelope x
  rw [← f.integral hu]
  apply integral_mono hi (Flow.stat_bounded f f hu.continuousOn).integrable
  intro x
  change m.P (f.z x) * (1 - m.P (f.z x)) ≤ f.p x * U (f.z x)
  rw [m.variance, h x, V, mul_assoc (f.z x * (1 - f.z x))]
  exact mul_le_mul_of_nonneg_left (hl _ (f.mem x))
    (mul_pos (f.pos x) (sub_pos.mpr (f.lt x))).le

end Model

end BrightABC.Quantile
