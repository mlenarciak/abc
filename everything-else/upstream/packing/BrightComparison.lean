import BrightPacking

/-!
# From a finite code bound to lattice packing

Integration over a single fundamental parallelepiped bypasses boundary
effects and the need to normalize density in expanding cubes.
-/

noncomputable section

open Real Filter Topology
open UniqueFactorizationMonoid (radical)

namespace BrightABC

open MeasureTheory Module
open scoped ENNReal

variable {ι : Type} [Fintype ι]

def taxi (x y : ι → ℝ) : ℝ := ∑ i, |x i - y i|

/-- Every finite code inside S of minimum Manhattan distance r. -/
def LocalCode (S : Set (ι → ℝ)) (r C : ℝ) : Prop :=
  ∀ (J : Type) [Fintype J] (x : J → ι → ℝ), (∀ j, x j ∈ S) →
    (∀ i j, i ≠ j → r ≤ taxi (x i) (x j)) → (Fintype.card J : ℝ) ≤ C

lemma LocalCode.tsum {S : Set (ι → ℝ)} {r C : ℝ}
    (h : LocalCode S r C) {G : Type} (f : G → ι → ℝ)
    (hf : ∀ i j, i ≠ j → r ≤ taxi (f i) (f j)) :
    ∑' i : G, S.indicator (1 : (ι → ℝ) → ℝ≥0∞) (f i) ≤ ENNReal.ofReal C := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  let U := T.filter (fun i => f i ∈ S)
  have hc := h U (fun i => f i.val) (fun i => (Finset.mem_filter.mp i.property).2)
    (fun i j hij => hf i.val j.val (fun he => hij (Subtype.ext he)))
  have ht := ENNReal.ofReal_le_ofReal hc
  rw [Fintype.card_coe, ENNReal.ofReal_natCast] at ht
  have he : (∑ i ∈ T, S.indicator (1 : (ι → ℝ) → ℝ≥0∞) (f i)) = U.card := by
    rw [Finset.sum_indicator_eq_sum_filter T (fun _ => (1 : (ι → ℝ) → ℝ≥0∞))
      (fun _ => S) f]
    simp [U]
  exact he.le.trans ht

abbrev SpanGroup (b : Basis ι ℝ (ι → ℝ)) :=
  (Submodule.span ℤ (Set.range b)).toAddSubgroup

lemma span_countable (b : Basis ι ℝ (ι → ℝ)) : Countable (SpanGroup b) := by
  have hc (z : SpanGroup b) : ∃ c : ι → ℤ, ∑ i, c i • b i = z.val :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp z.property
  choose c hc using hc
  refine Function.Injective.countable (f := c) ?_
  intro x y he
  apply Subtype.ext
  rw [← hc x, he, hc y]

variable [DecidableEq ι]

def columns (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) : Basis ι ℝ (ι → ℝ) :=
  (Pi.basisFun ℝ ι).map (A.toLinearEquiv (Pi.basisFun ℝ ι) (isUnit_iff_ne_zero.mpr ha))

lemma columns_apply (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) (i j : ι) :
    columns A ha i j = A j i := by
  simp only [columns, Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin',
    Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]

lemma columns_det (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) :
    (Matrix.of (columns A ha)).det = A.det := by
  have he : Matrix.of (columns A ha) = A.transpose := by
    ext i j
    exact columns_apply A ha i j
  rw [he, Matrix.det_transpose]

lemma translate_separated (A : Matrix ι ι ℝ) (ha : A.det ≠ 0)
    {r : ℝ} (hmin : ∀ z : ι → ℤ, z ≠ 0 → r ≤ l1 A z)
    (x : ι → ℝ) (i j : SpanGroup (columns A ha)) (hij : i ≠ j) :
    r ≤ taxi (i +ᵥ x) (j +ᵥ x) := by
  have hv : i.val - j.val ∈ Submodule.span ℤ (Set.range (columns A ha)) :=
    Submodule.sub_mem _ i.property j.property
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  have hn : z ≠ 0 := by
    intro he
    rw [he] at hz
    simp at hz
    exact hij (Subtype.ext (sub_eq_zero.mp hz.symm))
  have hg (k : ι) : A.mulVec (fun i => (z i : ℝ)) k = (i.val - j.val) k := by
    rw [← hz]
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, columns_apply, mul_comm]
  refine (hmin z hn).trans_eq ?_
  unfold l1 taxi
  apply Finset.sum_congr rfl
  intro k _
  rw [hg]
  change |i.val k - j.val k| = |i.val k + x k - (j.val k + x k)|
  rw [add_sub_add_right_eq_sub]

/-- Integrating the finite-code inequality over one fundamental
parallelepiped gives an exact volume comparison. No boundedness of
the measurable set is needed. -/
theorem LocalCode.volume_le {S : Set (ι → ℝ)} {r C : ℝ} (h : LocalCode S r C)
    (hS : MeasurableSet S) (A : Matrix ι ι ℝ) (ha : A.det ≠ 0)
    (hmin : ∀ z : ι → ℤ, z ≠ 0 → r ≤ l1 A z) :
    MeasureTheory.volume S ≤ ENNReal.ofReal C * ENNReal.ofReal |A.det| := by
  let b := columns A ha
  let F := ZSpan.fundamentalDomain b
  let f := S.indicator (1 : (ι → ℝ) → ℝ≥0∞)
  have hc := span_countable b
  have hf : Measurable f := measurable_const.indicator hS
  have hD := ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have hd : MeasureTheory.volume F = ENNReal.ofReal |A.det| := by
    rw [ZSpan.volume_fundamentalDomain, columns_det]
  have hm (g : SpanGroup b) :
      AEMeasurable (fun x => f (g +ᵥ x)) (MeasureTheory.volume.restrict F) :=
    (hf.comp (measurable_const_vadd g)).aemeasurable
  calc
    _ = ∑' g : SpanGroup b, ∫⁻ x in F, f (g +ᵥ x) := by
      rw [← lintegral_indicator_one hS]
      exact hD.lintegral_eq_tsum'' f
    _ = ∫⁻ x in F, ∑' g : SpanGroup b, f (g +ᵥ x) := (lintegral_tsum hm).symm
    _ ≤ ∫⁻ _x in F, ENNReal.ofReal C := by
      apply lintegral_mono
      intro x
      exact h.tsum (fun g : SpanGroup b => g +ᵥ x) (translate_separated A ha hmin x)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, hd]

theorem LocalCode.volumeReal_le {S : Set (ι → ℝ)} {r C : ℝ} (h : LocalCode S r C)
    (hS : MeasurableSet S) (hC : 0 ≤ C) (A : Matrix ι ι ℝ) (ha : A.det ≠ 0)
    (hmin : ∀ z : ι → ℤ, z ≠ 0 → r ≤ l1 A z) :
    MeasureTheory.volume.real S ≤ C * |A.det| := by
  have he := h.volume_le hS A ha hmin
  rw [← ENNReal.ofReal_mul hC] at he
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) he)

omit [DecidableEq ι] in
lemma l1_smul {t : ℝ} (ht : 0 ≤ t) (A : Matrix ι ι ℝ) (z : ι → ℤ) :
    l1 (t • A) z = t * l1 A z := by
  unfold l1
  simp [Matrix.smul_mulVec, abs_mul, abs_of_nonneg ht, Finset.mul_sum]

/-- Comparison at a prescribed local distance, for an arbitrary
full-rank lattice tested at distance r. -/
theorem LocalCode.scaled {S : Set (ι → ℝ)} {d r C : ℝ} (h : LocalCode S d C)
    (hS : MeasurableSet S) (hC : 0 ≤ C) (hd : 0 < d)
    (A : Matrix ι ι ℝ) (ha : A.det ≠ 0) (hr : 0 < r)
    (hmin : ∀ z : ι → ℤ, z ≠ 0 → r ≤ l1 A z) :
    r ^ Fintype.card ι * MeasureTheory.volume.real S ≤
      C * d ^ Fintype.card ι * |A.det| := by
  have ht := div_pos hd hr
  have hi : ((d / r) • A).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ht.ne') ha
  have hscaled (z : ι → ℤ) (hz : z ≠ 0) : d ≤ l1 ((d / r) • A) z := by
    rw [l1_smul ht.le]
    simpa only [div_mul_cancel₀ _ hr.ne'] using
      mul_le_mul_of_nonneg_left (hmin z hz) ht.le
  have hv := h.volumeReal_le hS hC _ hi hscaled
  rw [Matrix.det_smul, abs_mul, abs_of_pos (pow_pos ht _), div_pow] at hv
  calc
    _ ≤ r ^ Fintype.card ι *
      (C * (d ^ Fintype.card ι / r ^ Fintype.card ι * |A.det|)) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by field_simp

end BrightABC
