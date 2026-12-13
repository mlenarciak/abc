import BrightFlowModel
import BrightBessel

/-!
# Scalar projections from weighted polynomials
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

variable {J : Type}

structure Tests (J : Type) where
  Y : J → ℝ → ℝ
  dY : J → ℝ → ℝ
  deriv : ∀ j t, HasDerivAt (Y j) (dY j t) t
  cont : ∀ j, Continuous (dY j)

namespace Tests

variable (q : Tests J) (m : Model)

def metric (i j : J) := ∫ t in (0 : ℝ)..1, m.V t * (q.dY i t * q.dY j t)
def mass (i : J) := ∫ t in (0 : ℝ)..1, m.D t * q.Y i t ^ 2
def meanTest (i : J) := ∫ t in (0 : ℝ)..1, m.P t * q.dY i t
def norm (i : J) := √(q.metric m i i)
def weight (i : J) := q.mass m i / q.metric m i i
def normY (i : J) (t : ℝ) := q.Y i t / q.norm m i

lemma continuous (i : J) : Continuous (q.Y i) :=
  continuous_iff_continuousAt.mpr fun t => (q.deriv i t).continuousAt

structure Valid : Prop where
  energy : ∀ i, 0 < q.metric m i i
  off : ∀ i j, i ≠ j → q.metric m i j = 0
  centered : ∀ j, q.meanTest m j = q.Y j 1
  positive : ∀ j, 0 < q.mass m j

def projection (f : Flow) : Projection J where
  G := (m.law f).z
  code := f.z
  Y := q.normY m
  g j x := -(f.p x * q.dY j (f.z x)) / q.norm m j

variable {q m} {f : Flow}

lemma Valid.norm_pos (h : q.Valid m) (i : J) : 0 < q.norm m i :=
  sqrt_pos.mpr (h.energy i)

lemma Valid.weight_pos (h : q.Valid m) (i : J) : 0 < q.weight m i :=
  div_pos (h.positive i) (h.energy i)

lemma scalar_product (h : m.Follows f) (q : Tests J) (i j : J) :
    (∫ x, (q.projection m f).g i x * (q.projection m f).g j x) =
      q.metric m i j / (q.norm m i * q.norm m j) := by
  let U := fun t => m.V t * (q.dY i t * q.dY j t)
  have hc : Continuous U := m.V_cont.mul ((q.cont i).mul (q.cont j))
  have he (x : ℝ) : (q.projection m f).g i x * (q.projection m f).g j x =
      f.p x * U (f.z x) / (q.norm m i * q.norm m j) := by
    simp only [projection, U, h x, div_mul_div_comm]
    ring
  simp_rw [he]
  rw [integral_div, f.integral hc]
  rfl

lemma Valid.normal (hv : q.Valid m) (h : m.Follows f) (i : J) :
    (∫ x, (q.projection m f).g i x * (q.projection m f).g i x) = 1 := by
  rw [scalar_product h, norm, ← sq, sq_sqrt (hv.energy i).le, div_self (hv.energy i).ne']

lemma Valid.test_L2 (hv : q.Valid m) (h : m.Follows f) (i : J) :
    MemLp ((q.projection m f).g i) 2 := by
  have hc : Continuous ((q.projection m f).g i) :=
    (f.cont.mul ((q.cont i).comp f.continuous)).neg.div_const _
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  by_contra he
  have hh := integral_undef he
  simp only [sq, hv.normal h i] at hh
  exact one_ne_zero hh

lemma tail (q : Tests J) (f : Flow) (i : J) (x : ℝ) :
    (∫ t in Ici x, f.p t * q.dY i (f.z t)) = q.Y i 1 - q.Y i (f.z x) := by
  have hd (t : ℝ) : HasDerivAt (q.Y i ∘ f.z) (f.p t * q.dY i (f.z t)) t := by
    rw [mul_comm]
    exact (q.deriv i _).comp t (f.deriv t)
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    (Flow.stat_bounded f f (q.cont i).continuousOn).integrable.integrableOn
    ((q.continuous i).continuousAt.tendsto.comp f.top)

lemma Valid.coordinate (hv : q.Valid m) (f : Flow) (i : J) (x : ℝ) :
    (∫ t, (q.projection m f).g i t * phi (q.projection m f).G x t) =
       (q.projection m f).Y i ((q.projection m f).code x) := by
  let U := fun t => m.P t * q.dY i t
  let R := fun t => f.p t * q.dY i (f.z t)
  have hc : Continuous U := m.P_cont.mul (q.cont i)
  have hi : Integrable R := (Flow.stat_bounded f f (q.cont i).continuousOn).integrable
  have he (t : ℝ) : (q.projection m f).g i t * phi (q.projection m f).G x t =
      (f.p t * U (f.z t) - (Ici x).indicator R t) / q.norm m i := by
    by_cases h : x ≤ t <;>
      simp only [projection, Model.law, U, R, Set.indicator, mem_Ici, phi, h, ↓reduceIte] <;> ring
  simp_rw [he]
  rw [integral_div, integral_sub (Flow.stat_bounded f f hc.continuousOn).integrable
    (hi.indicator measurableSet_Ici), integral_indicator measurableSet_Ici,
    f.integral hc]
  change (q.meanTest m i - (∫ t in Ici x, f.p t * q.dY i (f.z t))) / q.norm m i =
    q.Y i (f.z x) / q.norm m i
  rw [hv.centered, tail, sub_sub_cancel]

theorem Valid.orthogonal [DecidableEq J] (hv : q.Valid m)
    (h : m.Follows f) : (q.projection m f).Orthogonal where
  phi_sq t := (h.envelope.tail t).1
  g_sq i := hv.test_L2 h i
  norm i j := by
    by_cases he : i = j
    · subst j
      simpa using hv.normal h i
    simp [he, scalar_product h, hv.off i j he]
  coeff i x := hv.coordinate f i x

lemma Valid.stat (hv : q.Valid m) (f : Flow) (i : J) :
    Centered (m.law f).p
      (fun x => (q.projection m f).Y i ((q.projection m f).code x) ^ 2 - q.weight m i) := by
  have hc : Continuous (fun t => q.normY m i t ^ 2) :=
    ((q.continuous i).div_const _).pow _
  apply (Flow.stat_bounded (m.law f) f hc.continuousOn).centered
  let U := fun t => m.D t * q.Y i t ^ 2
  have he (x : ℝ) : (m.law f).p x * q.normY m i (f.z x) ^ 2 =
      f.p x * U (f.z x) / q.metric m i i := by
    simp only [Model.law, normY, norm, div_pow, sq_sqrt (hv.energy i).le, U]
    ring
  simp_rw [he]
  have hu : Continuous U := m.dcont.mul ((q.continuous i).pow _)
  rw [integral_div, f.integral hu]
  rfl

theorem Valid.chart [DecidableEq J] [Fintype J] (hv : q.Valid m) (h : m.Follows f) :
    ((q.projection m f).chart (m.law f).p (m.entropy f) (m.avgEnergy f) (q.weight m)).Valid := by
  have ha : 0 ≤ m.avgEnergy f :=
    integral_nonneg fun x => mul_nonneg ((m.law f).pos x).le
      (sub_nonneg.mpr ((m.law f).lt x).le)
  exact (hv.orthogonal h).valid (m.law f).density h.information
    h.envelope.centered (hv.stat f) hv.weight_pos ha

theorem Valid.witness [DecidableEq J] [Fintype J] [Nonempty J] (hv : q.Valid m)
    {ρ : J → ℝ} {rate : ℝ} (hb : BlockBound (q.normY m) ρ rate) (hρ : ∀ i, ρ i < 1)
    {E A : ℝ → ℝ} (he : Continuous E) (ha : Continuous A)
    (hel : ∀ t ∈ Icc (0 : ℝ) 1, E t ≤ m.D t * m.corr t)
    (hau : ∀ t ∈ Icc (0 : ℝ) 1, m.B t ≤ m.W t * A t)
    {h c : ℝ}
    (hH : h ≤ ∫ t in (0 : ℝ)..1, E t)
    (hC : (∫ t in (0 : ℝ)..1, A t) - ∑ j, q.weight m j * ρ j ≤ c)
    {g : ℝ} (gain : g ≤ h - log c - rate) :
    ∃ H, EntropyInput H rate ∧ exp (1 - H + rate) ≤ 2 / exp (1 + g) := by
  obtain ⟨f, hf⟩ := m.exists_follows
  let d := (q.projection m f).chart (m.law f).p (m.entropy f) (m.avgEnergy f) (q.weight m)
  have hd : d.Valid := hv.chart hf
  have hc : d.cost ρ ≤ 2 * c := by
    change 2 * (m.avgEnergy f - ∑ j, q.weight m j * ρ j) ≤ 2 * c
    linarith [hf.energy_upper ha hau]
  have hpos := hd.cost_pos hρ
  have hc' : 0 < c := by linarith
  have hh := log_le_log hpos hc
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) hc'.ne'] at hh
  have hu : 2 + h ≤ d.H :=
    (add_le_add_right hH 2).trans (m.entropy_lower f he hel)
  refine ⟨_, hd.entropy_rescaled hb hpos, ?_⟩
  rw [le_div_iff₀ (exp_pos _), ← exp_add,
    ← Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  linarith

end Tests

end BrightABC.Quantile
