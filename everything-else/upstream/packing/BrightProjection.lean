import BrightScaling

/-!
# Projecting the half-line embedding

Subtracting an arbitrary common function G from each half-line
indicator does not change squared distances. Orthonormal scalar tests
give a positive semidefinite residual after projection.
-/
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace

namespace BrightABC

variable {W J : Type} [Fintype W] [Fintype J]

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma projected_psd [DecidableEq J] (v : W → E) (g : J → E) (z : J → W → ℝ)
    (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then (1 : ℝ) else 0)
    (hz : ∀ i x, ⟪g i, v x⟫ = z i x) :
    (Matrix.of fun x y => ⟪v x, v y⟫ - ∑ j, z j x * z j y).PosSemidef := by
  let u := fun x => v x - ∑ j, z j x • g j
  have he (j : J) (x : W) : ⟪u x, g j⟫ = 0 := by
    rw [real_inner_comm]
    unfold u
    simp [inner_sub_right, inner_sum, real_inner_smul_right, hg, hz]
  have hi (x y : W) : ⟪u x, u y⟫ = ⟪v x, v y⟫ - ∑ j, z j x * z j y := by
    have hu : ⟪u x, u y⟫ = ⟪u x, v y⟫ := by
      change ⟪u x, v y - ∑ j, z j y • g j⟫ = _
      simp [inner_sub_right, inner_sum, real_inner_smul_right, he]
    rw [hu]
    simp [u, inner_sub_left, sum_inner, real_inner_smul_left, hz]
  rw [show (Matrix.of fun x y => ⟪v x, v y⟫ - ∑ j, z j x * z j y) =
      Matrix.gram ℝ u by ext x y; exact (hi x y).symm]
  exact Matrix.posSemidef_gram ℝ u

end

def phi (G : ℝ → ℝ) (x t : ℝ) : ℝ := (if x ≤ t then 1 else 0) - G t

def kernel (G : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ t, phi G x t * phi G y t

lemma phi_distance (G : ℝ → ℝ) (x y : ℝ) :
    (∫ t, (phi G x t - phi G y t) ^ 2) = |x - y| := by
  suffices h : ∀ a b : ℝ, a ≤ b →
      (∫ t, (phi G a t - phi G b t) ^ 2) = |a - b| by
    rcases le_total x y with hxy | hyx
    · exact h x y hxy
    simpa only [sub_sq_comm (phi G y _), abs_sub_comm y] using h y x hyx
  intro a b hab
  have he : (fun t => (phi G a t - phi G b t) ^ 2) =
      (Set.Ico a b).indicator (1 : ℝ → ℝ) := by
    funext t
    by_cases ha : a ≤ t
    · by_cases hb : b ≤ t
      · simp [phi, ha, hb, Set.indicator, not_lt.mpr hb]
      simp [phi, ha, hb, Set.indicator, lt_of_not_ge hb]
    have hb : ¬b ≤ t := fun ht => ha (hab.trans ht)
    simp [phi, ha, hb, Set.indicator]
  rw [he, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hab)]
  ring

lemma integral_inner {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ t, f t * g t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht ht'
  rw [ht, ht']
  exact mul_comm _ _

lemma kernel_distance {G : ℝ → ℝ} {a b : ℝ}
    (ha : MemLp (phi G a) 2) (hb : MemLp (phi G b) 2) :
    |a - b| = kernel G a a + kernel G b b - 2 * kernel G a b := by
  have he (t : ℝ) : (phi G a t - phi G b t) ^ 2 =
      (phi G a t * phi G a t + phi G b t * phi G b t) -
      2 * (phi G a t * phi G b t) := by ring
  have hi {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
      Integrable (fun t => f t * g t) := hf.integrable_mul hg
  rw [← phi_distance G]
  simp_rw [he]
  have hii : Integrable (fun t => phi G a t * phi G a t + phi G b t * phi G b t) :=
    (hi ha ha).add (hi hb hb)
  rw [integral_sub hii ((hi ha hb).const_mul 2),
    integral_add (hi ha ha) (hi hb hb), integral_const_mul]
  rfl

/-- Scalar hypotheses on the line. The signs in the coefficients
may be absorbed in g. -/
structure Projection (J : Type) where
  G : ℝ → ℝ
  code : ℝ → ℝ
  Y : J → ℝ → ℝ
  g : J → ℝ → ℝ

namespace Projection

variable (q : Projection J)

def residual (x y : ℝ) : ℝ :=
  kernel q.G x y - ∑ j, q.Y j (q.code x) * q.Y j (q.code y)

def chart (p : ℝ → ℝ) (H A : ℝ) (w : J → ℝ) : Chart J where
  density := p
  code := q.code
  Y := q.Y
  residual := q.residual
  H := H
  A := A
  w := w

lemma total (p : ℝ → ℝ) (H A : ℝ) (w : J → ℝ) (x : ℝ) :
    (q.chart p H A w).total x = kernel q.G x x := by
  simp [Chart.total, chart, residual, sq]

variable [DecidableEq J]

structure Orthogonal : Prop where
  phi_sq : ∀ t, MemLp (phi q.G t) 2
  g_sq : ∀ j, MemLp (q.g j) 2
  norm : ∀ i j, (∫ t, q.g i t * q.g j t) = if i = j then 1 else 0
  coeff : ∀ j x, (∫ t, q.g j t * phi q.G x t) = q.Y j (q.code x)

variable {q}

theorem Orthogonal.psd (h : q.Orthogonal) (x : W → ℝ) :
    (Matrix.of fun i j => q.residual (x i) (x j)).PosSemidef := by
  have hh := projected_psd (fun i => (h.phi_sq (x i)).toLp _)
    (fun j => (h.g_sq j).toLp _) (fun j i => q.Y j (q.code (x i)))
    (fun i j => (integral_inner (h.g_sq i) (h.g_sq j)).trans (h.norm i j))
    (fun j i => (integral_inner (h.g_sq j) (h.phi_sq (x i))).trans (h.coeff j (x i)))
  simp_rw [integral_inner] at hh
  exact hh

theorem Orthogonal.valid (h : q.Orthogonal)
    {p : ℝ → ℝ} {H A : ℝ} {w : J → ℝ}
    (hp : Density p)
    (hi : Centered p (fun x => -log (p x) - H))
    (ha : Centered p (fun x => kernel q.G x x - A))
    (hw : ∀ j, Centered p (fun x => q.Y j (q.code x) ^ 2 - w j))
    (hw' : ∀ j, 0 < w j) (hn : 0 ≤ A) : (q.chart p H A w).Valid where
  density := hp
  centered j := by
    rcases j with j | ( _ | _ )
    · exact hw j
    · exact hi
    simp only [Chart.stat, total]
    exact ha
  positive := hw'
  nonneg := hn
  psd _ _ x _ := h.psd x
  distance x y _ _ := by
    rw [total, total]
    simpa only [chart, residual, sub_add_cancel] using
      kernel_distance (h.phi_sq x) (h.phi_sq y)

end Projection

end BrightABC
