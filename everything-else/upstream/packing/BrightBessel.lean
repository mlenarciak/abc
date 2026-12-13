import BrightProjection

/-!
# Positivity of the cost and direct packing comparison
-/

noncomputable section
open Real MeasureTheory

namespace BrightABC

lemma Centered.expected {p f : ℝ → ℝ} {a : ℝ}
    (h : Centered p (fun x => f x - a)) (hp : Density p) :
    Integrable (fun x => p x * f x) ∧ (∫ x, p x * f x) = a := by
  have he : (fun x => p x * f x) =
      fun x => p x * (f x - a) + p x * a := by funext x; ring
  rw [he]
  refine ⟨h.first.add (hp.integrable.mul_const a), ?_⟩
  rw [integral_add h.first (hp.integrable.mul_const a), h.mean,
    integral_mul_const, hp.mass, zero_add, one_mul]

variable {J : Type} [Fintype J] {d : Chart J}

theorem Chart.Valid.bessel (hd : d.Valid) : ∑ j, d.w j ≤ d.A := by
  let f := fun j x => d.density x * d.Y j (d.code x) ^ 2
  have hf (j : J) : Integrable (f j) ∧ (∫ x, f j x) = d.w j :=
    Centered.expected (f := fun x => d.Y j (d.code x) ^ 2)
      (hd.centered (.inl j)) hd.density
  have hg := Centered.expected (f := d.total) (a := d.A)
    (hd.centered (.inr true)) hd.density
  have hu (x : ℝ) : ∑ j, f j x ≤ d.density x * d.total x := by
    by_cases h : d.density x = 0
    · simp [f, h]
    have hr : 0 ≤ d.residual x x :=
      (hd.psd Unit (fun _ => x) (fun _ => (hd.density.nonneg x).lt_of_ne (Ne.symm h))).diag_nonneg (i := ())
    unfold f
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) (hd.density.nonneg _)
  have hi (j : J) (_ : j ∈ Finset.univ) := (hf j).1
  have he := integral_mono (integrable_finsetSum _ hi) hg.1 hu
  rw [integral_finsetSum _ hi, hg.2] at he
  simpa only [fun j => (hf j).2] using he

theorem Chart.Valid.cost_pos [Nonempty J] (hd : d.Valid)
    {ρ : J → ℝ} (hρ : ∀ j, ρ j < 1) :
    0 < d.cost ρ := by
  have h : ∑ j, d.w j * ρ j < ∑ j, d.w j :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      mul_lt_of_lt_one_right (hd.positive j) (hρ j)
  exact mul_pos (by norm_num) (sub_pos.mpr (h.trans_le hd.bessel))

theorem Chart.Valid.generic [Nonempty J] (hd : d.Valid)
    {ρ : J → ℝ} {R : ℝ} (hb : BlockBound d.Y ρ R) (hρ : ∀ j, ρ j < 1) :
    DensityInput (exp (1 - d.H + log (d.cost ρ) + R)) := by
  apply (hd.entropy_rescaled hb (hd.cost_pos hρ)).density
  rw [show 1 - (d.H - log (d.cost ρ)) + R = 1 - d.H + log (d.cost ρ) + R by ring]

theorem Projection.Orthogonal.packing [DecidableEq J] [Nonempty J] {q : Projection J}
    (h : q.Orthogonal) {p : ℝ → ℝ} {H A : ℝ} {w : J → ℝ}
    (hp : Density p)
    (hi : Centered p (fun x => -log (p x) - H))
    (ha : Centered p (fun x => kernel q.G x x - A))
    (hw : ∀ j, Centered p (fun x => q.Y j (q.code x) ^ 2 - w j))
    (hw' : ∀ j, 0 < w j) {ρ : J → ℝ} {R : ℝ}
    (hb : BlockBound q.Y ρ R) (hρ : ∀ j, ρ j < 1)
    (gain : 0.05799 ≤ H - (2 - log 2) - log (2 * (A - ∑ j, w j * ρ j)) - R) :
    DensityInput packingBase := by
  have hn : 0 ≤ A := by
    rw [← (Centered.expected (f := fun x => kernel q.G x x) ha hp).2]
    refine integral_nonneg fun x => mul_nonneg (hp.nonneg _) ?_
    exact integral_nonneg fun t => mul_self_nonneg _
  have hd := h.valid hp hi ha hw hw' hn
  exact hd.packing hb (hd.cost_pos hρ) gain

end BrightABC
