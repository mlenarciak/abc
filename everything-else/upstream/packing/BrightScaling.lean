import BrightBlocks

/-!
# Entropy gain from one valid chart

Scaling the one-dimensional law preserves every normalized cosine.
The density argument is written on the support of the law, allowing
compact supports or densities with zeros.
-/

noncomputable section
open Real MeasureTheory Filter Topology

namespace BrightABC

variable {b c : ℝ} {p z : ℝ → ℝ} {I J : Type} [Fintype I] [Fintype J]

lemma Density.scale (hp : Density p) (hb : 0 < b) :
    Density (fun x => p (x / b) / b) where
  measurable := (hp.measurable.comp (measurable_id.div_const b)).div_const b
  nonneg x := div_nonneg (hp.nonneg _) hb.le
  integrable := (hp.integrable.comp_div hb.ne').div_const _
  mass := by
    rw [integral_div, Measure.integral_comp_div, hp.mass, smul_eq_mul, abs_of_pos hb,
      mul_one, div_self hb.ne']

lemma Centered.scale (hz : Centered p z) (hb : 0 < b) (c : ℝ) :
    Centered (fun x => p (x / b) / b) (fun x => c * z (x / b)) := by
  have he : (fun x => p (x / b) / b * (c * z (x / b))) =
      (fun x => (c / b) * (p (x / b) * z (x / b))) := by funext x; ring
  have he' : (fun x => p (x / b) / b * (c * z (x / b)) ^ 2) =
      (fun x => (c ^ 2 / b) * (p (x / b) * z (x / b) ^ 2)) := by funext x; ring
  constructor
  · exact measurable_const.mul (hz.measurable.comp (measurable_id.div_const b))
  · rw [he]
    exact (hz.first.comp_div hb.ne').const_mul _
  · rw [he']
    exact (hz.second.comp_div hb.ne').const_mul _
  · rw [he, integral_const_mul, Measure.integral_comp_div (fun t => p t * z t) b,
      hz.mean, smul_zero, mul_zero]

lemma Centered.on_support (hz : Centered p z) {w : ℝ → ℝ} (hw : Measurable w)
    (he : ∀ t, p t ≠ 0 → z t = w t) : Centered p w := by
  have h (k : ℕ) : (fun t => p t * w t ^ k) = (fun t => p t * z t ^ k) := by
    funext t
    by_cases h : p t = 0
    · simp [h]
    rw [he t h]
  have h' := h 1
  simp only [pow_one] at h'
  exact ⟨hw, h'.symm ▸ hz.first, (h 2).symm ▸ hz.second, h'.symm ▸ hz.mean⟩

lemma energy_scale (hb : 0 < b) (u : I → ℝ) :
    energy (fun i => √b * u i) = b * energy u := by
  simp only [energy, mul_pow, sq_sqrt hb.le, Finset.mul_sum]

lemma cosine_scale (hb : 0 < b) (u v : I → ℝ) :
    cosine (fun i => √b * u i) (fun i => √b * v i) = cosine u v := by
  unfold cosine
  rw [energy_scale hb, energy_scale hb, mul_mul_mul_comm b _ b, ← sq,
    sqrt_mul (sq_nonneg _), sqrt_sq hb.le]
  have he (i : I) : √b * u i * (√b * v i) = b * (u i * v i) := by
    rw [mul_mul_mul_comm, ← sq, sq_sqrt hb.le]
  simp_rw [he]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hb.ne']

theorem BlockBound.scale {Y : J → ℝ → ℝ} {ρ : J → ℝ} {R : ℝ}
    (h : BlockBound Y ρ R) (hb : 0 < b) :
    BlockBound (fun j t => √b * Y j t) ρ R := by
  intro w hw ε L δ hε hL hδ
  filter_upwards [h w hw ε L δ hε hL hδ] with n hn
  intro I W _ _ hI x B he hB hd ho
  refine hn I W hI x B ?_ hB hd ?_
  · intro j v
    have hh := he j v
    rw [energy_scale hb] at hh
    exact pos_of_mul_pos_right hh hb.le
  · intro v u hu
    simpa only [cosine_scale hb] using ho v u hu

namespace Chart

def scale (d : Chart J) (b : ℝ) : Chart J where
  density x := d.density (x / b) / b
  code x := d.code (x / b)
  Y j t := √b * d.Y j t
  residual x y := b * d.residual (x / b) (y / b)
  H := d.H + log b
  A := b * d.A
  w j := b * d.w j

variable {d : Chart J}

lemma scale_total (hb : 0 < b) (x : ℝ) :
    (d.scale b).total x = b * d.total (x / b) := by
  simp only [scale, total, mul_pow, sq_sqrt hb.le, mul_add, Finset.mul_sum]

lemma scale_cost (ρ : J → ℝ) : (d.scale b).cost ρ = b * d.cost ρ := by
  simp only [scale, cost, mul_assoc, ← Finset.mul_sum]
  ring

lemma Valid.scale_stat (hd : d.Valid) (hb : 0 < b) (j : J ⊕ Bool) :
    Centered (d.scale b).density ((d.scale b).stat j) := by
  have hh := (hd.centered j).scale hb b
  rcases j with j | ( _ | _ )
  · simpa only [stat, scale, mul_pow, sq_sqrt hb.le, mul_sub] using hh
  · refine ((hd.centered (.inr false)).scale hb 1).on_support ?_ ?_
    · exact (hd.density.scale hb).measurable.log.neg.sub_const (d.H + log b)
    intro x hx
    have hn : d.density (x / b) ≠ 0 := left_ne_zero_of_mul
      (show d.density (x / b) * b⁻¹ ≠ 0 by rwa [← div_eq_mul_inv])
    simp only [stat, scale, log_div hn hb.ne']
    ring
  · simp only [stat, scale_total hb] at *
    simpa only [scale, mul_sub] using hh

theorem Valid.scale (hd : d.Valid) (hb : 0 < b) : (d.scale b).Valid where
  density := hd.density.scale hb
  centered := hd.scale_stat hb
  positive j := mul_pos hb (hd.positive j)
  nonneg := mul_nonneg hb.le hd.nonneg
  psd W _ x h := by
    have hh := hd.psd W (fun v => x v / b)
      (fun v => (div_pos_iff_of_pos_right hb).mp (h v))
    exact hh.smul hb.le
  distance x y hx hy := by
    have hh := hd.distance (x / b) (y / b) ((div_pos_iff_of_pos_right hb).mp hx)
      ((div_pos_iff_of_pos_right hb).mp hy)
    rw [← sub_div, abs_div, abs_of_pos hb, div_eq_iff hb.ne'] at hh
    rw [hh, scale_total hb, scale_total hb]
    have he (u v : ℝ) : √b * u * (√b * v) = b * (u * v) := by
      rw [mul_mul_mul_comm, ← sq, sq_sqrt hb.le]
    simp only [Chart.scale, he, ← Finset.mul_sum]
    ring

theorem Valid.entropy_rescaled {ρ : J → ℝ} {R : ℝ} (hd : d.Valid)
    (hb : BlockBound d.Y ρ R) (hC : 0 < d.cost ρ) :
    EntropyInput (d.H - log (d.cost ρ)) R := by
  apply entropy_rescale hC
  intro b hpos hsmall
  exact (hd.scale hpos).entropy (hb.scale hpos) ((scale_cost ρ).trans_lt hsmall)

theorem Valid.packing {ρ : J → ℝ} {R : ℝ} (hd : d.Valid)
    (hb : BlockBound d.Y ρ R) (hC : 0 < d.cost ρ)
    (gain : 0.05799 ≤ d.H - (2 - log 2) - log (d.cost ρ) - R) :
    DensityInput packingBase := by
  apply (hd.entropy_rescaled hb hC).density
  unfold packingBase
  rw [← exp_log (show (0 : ℝ) < 2 by norm_num), ← exp_add, exp_le_exp]
  linarith

end Chart

end BrightABC
