import BrightMoments
import BrightEntropy

/-!
# Typical sets by a quadratic witness

For a fixed finite collection of centered statistics, subtract the sum
of their squared normalized deviations from 1. Its product-weighted
integral is 1−O(1/n). Where the witness is positive all tests hold.
Including centered information among the tests gives the entropy
volume bound needed in the packing argument.
-/

noncomputable section
open Real MeasureTheory Filter
open scoped ENNReal

namespace BrightABC

variable {ι J : Type} [Fintype ι] [Fintype J]

lemma witness_set {g : (ι → ℝ) → ℝ} (hm : Measurable g) (hi : Integrable g)
    (ht : 1 / 2 < ∫ x, g x) {B : ℝ} (hB : 0 < B)
    (hu : ∀ x, 0 < g x → g x ≤ B) :
    ∃ S : Set (ι → ℝ), MeasurableSet S ∧ (1 / 2) / B < MeasureTheory.volume.real S ∧
      ∀ x ∈ S, 0 < g x := by
  let T := {x | 0 < g x}
  have hT : MeasurableSet T := measurableSet_lt measurable_const hm
  have he : ENNReal.ofReal ((1 / 2) / B) < MeasureTheory.volume T := by
    by_contra! hle
    have hfin : MeasureTheory.volume T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hg : Integrable (T.indicator (fun _ => B)) :=
      (integrable_indicator_iff hT).mpr (integrableOn_const hfin)
    have hcomp : g ≤ T.indicator (fun _ => B) := by
      intro x
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx]
        exact hu x hx
      rw [Set.indicator_of_notMem hx]
      exact le_of_not_gt hx
    have hbound := integral_mono hi hg hcomp
    rw [integral_indicator hT, setIntegral_const, smul_eq_mul] at hbound
    have hv := ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    exact ht.not_ge (hbound.trans ((le_div_iff₀ hB).mp hv))
  obtain ⟨S, hS, hsub, hV, hfin⟩ := Measure.exists_subset_measure_lt_top hT he
  refine ⟨S, hS, ?_, fun x hx => hsub hx⟩
  have hev := ENNReal.toReal_strict_mono hfin.ne hV
  rw [ENNReal.toReal_ofReal (by positivity)] at hev
  exact hev

def witness (p : ℝ → ℝ) (z : J → ℝ → ℝ) (ε : ℝ) (x : ι → ℝ) : ℝ :=
  weight p x - (∑ j, squareTerm p (z j) x) / ((Fintype.card ι : ℝ) * ε) ^ 2

def Typical (p : ℝ → ℝ) (z : J → ℝ → ℝ) (ε : ℝ) (x : ι → ℝ) : Prop :=
  (∀ i, 0 < p (x i)) ∧ ∀ j, |∑ i, z j (x i)| < (Fintype.card ι : ℝ) * ε

variable {p : ℝ → ℝ} {z : J → ℝ → ℝ}

lemma witness_measurable (hp : Density p) (hz : ∀ j, Centered p (z j)) (ε : ℝ) :
    Measurable (witness (ι := ι) p z ε) := by
  have h1 := hp.measurable
  have h2 (j : J) := (hz j).measurable
  unfold witness squareTerm weight
  fun_prop

lemma witness_integrable (hp : Density p) (hz : ∀ j, Centered p (z j)) (ε : ℝ) :
    Integrable (witness (ι := ι) p z ε) :=
  hp.weight_integrable.sub
    ((integrable_finsetSum _ (fun j _ => (hz j).square_integrable hp)).div_const _)

lemma witness_integral (hp : Density p) (hz : ∀ j, Centered p (z j)) (ε : ℝ) :
    (∫ x : ι → ℝ, witness p z ε x) =
      1 - ((Fintype.card ι : ℝ) * ∑ j, variance p (z j)) /
          ((Fintype.card ι : ℝ) * ε) ^ 2 := by
  unfold witness
  have hs : Integrable (fun x : ι → ℝ => ∑ j, squareTerm p (z j) x) :=
    integrable_finsetSum _ (fun j _ => (hz j).square_integrable hp)
  rw [integral_sub hp.weight_integrable (hs.div_const _), hp.weight_mass,
    integral_div, integral_finsetSum _ (fun j _ => (hz j).square_integrable hp),
    Finset.mul_sum]
  have he : (∑ j, ∫ x : ι → ℝ, squareTerm p (z j) x) =
      ∑ j, (Fintype.card ι : ℝ) * variance p (z j) :=
    Finset.sum_congr rfl fun j _ => (hz j).square_integral hp
  rw [he]

lemma witness_le_weight (hp : Density p) (z : J → ℝ → ℝ) (ε : ℝ) (x : ι → ℝ) :
    witness p z ε x ≤ weight p x := by
  apply sub_le_self
  exact div_nonneg (Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp.weight_nonneg x) (sq_nonneg _)) (sq_nonneg _)

lemma typical_of_positive (hp : Density p) {ε : ℝ} (hε : 0 < ε)
    (hn : 0 < Fintype.card ι) {x : ι → ℝ} (hx : 0 < witness p z ε x) :
    Typical p z ε x := by
  have hw := hx.trans_le (witness_le_weight hp z ε x)
  constructor
  · intro i
    refine lt_of_le_of_ne (hp.nonneg _) ?_
    intro he
    exact hw.ne' (Finset.prod_eq_zero (Finset.mem_univ i) he.symm)
  intro j
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hc : squareTerm p (z j) x ≤ ∑ j, squareTerm p (z j) x :=
    Finset.single_le_sum (f := fun j => squareTerm p (z j) x)
      (fun i _ => mul_nonneg (hp.weight_nonneg x) (sq_nonneg _)) (Finset.mem_univ j)
  have he := (div_lt_iff₀ (sq_pos_of_pos (mul_pos hn' hε))).mp (sub_pos.mp hx)
  have hl := lt_of_mul_lt_mul_left (hc.trans_lt he) hw.le
  exact abs_lt_of_sq_lt_sq hl (by positivity)

omit [Fintype J] in
lemma weight_le_exp {H : ℝ} (j₀ : J)
    (hinfo : ∀ t, 0 < p t → z j₀ t = -log (p t) - H)
    {ε : ℝ} {x : ι → ℝ} (hx : Typical p z ε x) :
    weight p x ≤ exp (-(Fintype.card ι : ℝ) * (H - ε)) := by
  have hw : 0 < weight p x := Finset.prod_pos fun i _ => hx.1 i
  have he := (abs_lt.mp (hx.2 j₀)).1
  have hh (i : ι) := hinfo _ (hx.1 i)
  simp_rw [hh, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at he
  rw [← exp_log hw, Real.exp_le_exp, weight, Real.log_prod (fun i _ => (hx.1 i).ne')]
  linarith

theorem typical_set {H ε δ : ℝ} (hp : Density p) (hz : ∀ j, Centered p (z j))
    (j₀ : J) (hinfo : ∀ t, 0 < p t → z j₀ t = -log (p t) - H)
    (hε : 0 < ε) (hn : 0 < Fintype.card ι)
    (hvar : 2 * (∑ j, variance p (z j)) < (Fintype.card ι : ℝ) * ε ^ 2)
    (hsize : log 2 ≤ (Fintype.card ι : ℝ) * (δ - ε)) :
    ∃ S : Set (ι → ℝ), MeasurableSet S ∧
      exp (Fintype.card ι * (H - δ)) ≤ MeasureTheory.volume.real S ∧
      ∀ x ∈ S, Typical p z ε x := by
  have hn' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hi : 1 / 2 < ∫ x : ι → ℝ, witness p z ε x := by
    rw [witness_integral hp hz]
    have hc : ((Fintype.card ι : ℝ) * ∑ j, variance p (z j)) /
          ((Fintype.card ι : ℝ) * ε) ^ 2 < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_lt_mul_of_pos_left hvar hn']
    linarith
  have hu (x : ι → ℝ) (hx : 0 < witness p z ε x) :
      witness p z ε x ≤ exp (-(Fintype.card ι : ℝ) * (H - ε)) :=
    (witness_le_weight hp z ε x).trans
      (weight_le_exp j₀ hinfo (typical_of_positive hp hε hn hx))
  obtain ⟨S, hS, hV, hs⟩ :=
    witness_set (witness_measurable hp hz ε) (witness_integrable hp hz ε) hi (exp_pos _) hu
  refine ⟨S, hS, ?_, fun x hx => typical_of_positive hp hε hn (hs x hx)⟩
  apply le_trans _ hV.le
  rw [le_div_iff₀ (exp_pos _), ← exp_add, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = exp ((Fintype.card ι : ℝ) * (H - δ) +
        -(Fintype.card ι : ℝ) * (H - ε) + log 2) := by rw [exp_add _ (log 2), exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)

/-- A local code theorem on empirical tests. The tolerance on the
statistics can be arbitrarily small at each fixed rate slack. -/
def TypicalInput (p : ℝ → ℝ) (z : J → ℝ → ℝ) (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = n →
      LocalCode {x : I → ℝ | Typical p z ε x} n (exp (n * (R + δ)))

theorem TypicalInput.entropy {H R : ℝ} (h : TypicalInput p z R)
    (hp : Density p) (hz : ∀ j, Centered p (z j))
    (j₀ : J) (hinfo : ∀ t, 0 < p t → z j₀ t = -log (p t) - H) :
    EntropyInput H R := by
  intro δ hδ
  obtain ⟨τ, hτ, hc⟩ := h δ hδ
  let ε := min τ (δ / 2)
  have he : 0 < ε := lt_min hτ (by positivity)
  have het : ε ≤ τ := min_le_left _ _
  have hed : 0 < δ - ε := by
    have := min_le_right τ (δ / 2)
    dsimp [ε]
    linarith
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hc, eventually_gt_atTop 0,
    (hn.atTop_mul_const (sq_pos_of_pos he)).eventually
      (eventually_gt_atTop (2 * ∑ j, variance p (z j))),
    (hn.atTop_mul_const hed).eventually (eventually_ge_atTop (log 2))]
    with n hc hn hvar hsize
  intro I _ _ hI
  subst n
  obtain ⟨S, hS, hV, hs⟩ := typical_set hp hz j₀ hinfo he hn hvar hsize
  refine ⟨S, hS, hV, ?_⟩
  intro K _ x hxs hsep
  apply hc I rfl K x _ hsep
  intro k
  obtain ⟨hpos, hj⟩ := hs (x k) (hxs k)
  exact ⟨hpos, fun j => (hj j).trans_le (mul_le_mul_of_nonneg_left het (by positivity))⟩

end BrightABC
