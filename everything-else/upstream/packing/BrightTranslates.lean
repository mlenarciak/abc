import BrightEntropy

/-!
# Translative packing from local codes

The bound counts every finite separated configuration in a sufficiently
large cube. Its side length can tend to infinity through arbitrary reals
and its center may vary with the configuration. The argument does not
assume periodicity of the packing.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BrightABC

variable {I J : Type} [Fintype I] [Fintype J]

namespace Translate

def cube (T : ℝ) : Set (I → ℝ) := Icc (fun _ => -T) (fun _ => T)

lemma cube_volume {T : ℝ} (hT : 0 ≤ T) :
    MeasureTheory.volume.real (cube (I := I) T) = (2 * T) ^ Fintype.card I := by
  rw [Measure.real_def, cube, Real.volume_Icc_pi_toReal (fun _ => neg_le_self hT)]
  simp [sub_neg_eq_add, two_mul]

lemma compact_part {S : Set (I → ℝ)} (hS : MeasurableSet S) {V : ℝ}
    (hV : 0 < V) (hv : V < MeasureTheory.volume.real S) :
    ∃ K ⊆ S, IsCompact K ∧ V < MeasureTheory.volume.real K := by
  have hn : MeasureTheory.volume S ≠ ⊤ := by
    intro he
    rw [Measure.real_def, he, ENNReal.toReal_top] at hv
    linarith
  obtain ⟨K, hKS, hK, hh⟩ :=
    hS.exists_lt_isCompact_of_ne_top hn ((ENNReal.ofReal_lt_iff_lt_toReal hV.le hn).mpr hv)
  exact ⟨K, hKS, hK, (ENNReal.ofReal_lt_iff_lt_toReal hV.le hK.measure_lt_top.ne).mp hh⟩

lemma shifts {K : Set (I → ℝ)} {d C : ℝ} (hc : LocalCode K d C)
    (x : J → I → ℝ) (hs : ∀ i j, i ≠ j → d ≤ taxi (x i) (x j)) (v : I → ℝ) :
    ∑ j, K.indicator (1 : (I → ℝ) → ℝ) (x j + v) ≤ C := by
  classical
  let U := Finset.univ.filter (fun j => x j + v ∈ K)
  have he := hc U (fun j => x j.val + v) (fun j => (Finset.mem_filter.mp j.property).2)
    (fun i j hij => by
      simpa only [taxi, Pi.add_apply, add_sub_add_right_eq_sub] using
        hs i.val j.val (fun h => hij (Subtype.ext h)))
  rw [Finset.sum_indicator_eq_sum_filter _ (fun _ => (1 : (I → ℝ) → ℝ))
    (fun _ => K) (fun j => x j + v)]
  rw [Fintype.card_coe] at he
  simpa [U] using he

theorem finite_window {K : Set (I → ℝ)} (hk : IsCompact K) {d C : ℝ}
    (hc : LocalCode K d C) {B T : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y ∈ K, ‖y‖ ≤ B) (hT : 0 ≤ T) (x : J → I → ℝ)
    (hx : ∀ j i, |x j i| ≤ T) (hs : ∀ i j, i ≠ j → d ≤ taxi (x i) (x j)) :
    Fintype.card J * MeasureTheory.volume.real K ≤ C * (2 * (T+B)) ^ Fintype.card I := by
  classical
  let f := K.indicator (1 : (I → ℝ) → ℝ)
  let W := cube (I := I) (T+B)
  have hw : IsCompact W := isCompact_Icc
  have hf : Integrable f :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hi (j : J) : Integrable (fun y => f (x j + y)) := hf.comp_add_left (x j)
  have he : (∫ y, ∑ j, f (x j + y)) = Fintype.card J * MeasureTheory.volume.real K := by
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp_rw [integral_add_left_eq_self f]
    simp [f, integral_indicator_one hk.measurableSet]
  have hw' : Integrable (W.indicator (fun _ => C)) :=
    (integrable_indicator_iff hw.measurableSet).mpr (integrableOn_const hw.measure_lt_top.ne)
  have hv : (∫ y, W.indicator (fun _ => C) y) = C * (2 * (T+B)) ^ Fintype.card I := by
    rw [integral_indicator_const C hw.measurableSet, smul_eq_mul, mul_comm, cube_volume (add_nonneg hT hB)]
  rw [← he, ← hv]
  refine integral_mono (integrable_finsetSum _ (fun j _ => hi j)) hw' ?_
  intro y
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy]
    exact shifts hc x hs y
  rw [indicator_of_notMem hy]
  refine le_of_eq (Finset.sum_eq_zero (fun j _ => ?_))
  apply indicator_of_notMem
  intro hj
  apply hy
  have h (i : I) : |y i| ≤ T + B := by
    have hh := (norm_le_pi_norm (x j + y) i).trans (hb _ hj)
    rw [Real.norm_eq_abs, Pi.add_apply] at hh
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (hx j i)).2, (abs_le.mp hh).1],
      by linarith [(abs_le.mp (hx j i)).1, (abs_le.mp hh).2]⟩
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

lemma window {S : Set (I → ℝ)} (hS : MeasurableSet S) {d C V : ℝ} (hc : LocalCode S d C)
    (hV : 0 < V) (hv : V < MeasureTheory.volume.real S) :
    ∀ᶠ T : ℝ in atTop, ∀ (J : Type) [Fintype J] (x : J → I → ℝ),
      (∀ j i, |x j i| ≤ T) → (∀ i j, i ≠ j → d ≤ taxi (x i) (x j)) →
      Fintype.card J * V ≤ C * (2 * T) ^ Fintype.card I := by
  obtain ⟨K, hKS, hk, hkv⟩ := compact_part hS hV hv
  obtain ⟨b, hb⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have hb' (x : I → ℝ) (hx : x ∈ K) : ‖x‖ ≤ B := (hb _ hx).trans (le_max_left _ _)
  have hc' : LocalCode K d C :=
    fun J _ x hm hs => hc J x (fun j => hKS (hm j)) hs
  have hlim : Tendsto (fun T : ℝ => V * (1 + B / T) ^ Fintype.card I) atTop (𝓝 V) := by
    have hu : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((hu.const_add 1).pow (Fintype.card I)).const_mul V
  filter_upwards [hlim.eventually (gt_mem_nhds hkv), eventually_gt_atTop 0] with T ht hT
  intro J _ x hx hs
  have hd := finite_window hk hc' hB hb' hT.le x hx hs
  have hp : 0 < 1 + B/T := by positivity
  apply le_of_mul_le_mul_right _ (pow_pos hp (Fintype.card I))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (Fintype.card J))).trans (hd.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact le_of_eq (by rw [show 2 * T * (1 + B/T) = 2 * (T+B) by field_simp])

def Bound (N : ℕ) (D : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = N →
    ∀ r : ℝ, 0 < r → ∀ᶠ T : ℝ in atTop,
      ∀ (c : I → ℝ) (J : Type) [Fintype J] (x : J → I → ℝ),
        (∀ j i, |x j i - c i| ≤ T) → (∀ i j, i ≠ j → r ≤ taxi (x i) (x j)) →
        Fintype.card J * r ^ N ≤ D ^ N * N.factorial * (2 * T) ^ N

def Input (D : ℝ) : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ N : ℕ in atTop, Bound N (D * a)

theorem region {N : ℕ} {H R D : ℝ} (h : Region N H R) (hn : 0 < N)
    (hd : exp (1 - H + R) < D) : Bound N D := by
  intro I _ _ hI r hr
  obtain ⟨S, hS, hvol, hc⟩ := h I hI
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hd' := (exp_pos _).trans hd
  let V := exp (N * (1 + R - log D))
  have hv : V < MeasureTheory.volume.real S := by
    refine lt_of_lt_of_le (exp_lt_exp.mpr (mul_lt_mul_of_pos_left ?_ hn')) hvol
    linarith [(lt_log_iff_exp_lt hd').mpr hd]
  have he : exp (N * R) * exp (N : ℝ) = D ^ N * V := by
    unfold V
    nth_rw 1 [← exp_log hd']
    rw [← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    ring
  let s := (N : ℝ) / r
  have hp : 0 < s := div_pos hn' hr
  have hs : Tendsto (fun T => s*T) atTop atTop := tendsto_id.const_mul_atTop hp
  filter_upwards [hs.eventually (window hS hc (exp_pos _) hv), eventually_gt_atTop 0]
    with T hw ht
  intro c J _ x hx hsep
  let y (j : J) (i : I) := s * (x j i - c i)
  have hy (j : J) (i : I) : |y j i| ≤ s*T := by
    rw [show y j i = _ from rfl, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hx j i) hp.le
  have hsep' (i j : J) (hij : i ≠ j) : (N : ℝ) ≤ taxi (y i) (y j) := by
    have hu : taxi (y i) (y j) = s * taxi (x i) (x j) := by
      simp only [taxi, y, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hp,
        Finset.mul_sum]
    rw [hu]
    simpa only [s, div_mul_cancel₀ _ hr.ne'] using
      mul_le_mul_of_nonneg_left (hsep i j hij) hp.le
  have hh := hw J y hy hsep'
  rw [hI] at hh
  have hv' : 0 < V := exp_pos _
  apply le_of_mul_le_mul_right _ hv'
  calc
    _ = Fintype.card J * V * r ^ N := by ring
    _ ≤ exp (N * R) * (2 * (s*T)) ^ N * r ^ N :=
      mul_le_mul_of_nonneg_right hh (pow_nonneg hr.le _)
    _ = exp (N * R) * ((N : ℝ) ^ N * (2*T) ^ N) := by
      rw [mul_assoc, ← mul_pow, ← mul_pow]
      congr 2
      unfold s
      field_simp
    _ ≤ exp (N * R) * ((exp N * N.factorial) * (2*T) ^ N) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (power_factorial N) (by positivity)) (exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, he]
      ring

theorem entropy {H R D : ℝ} (h : EntropyInput H R) (hD : exp (1 - H + R) ≤ D) :
    Input D := by
  intro a ha
  have hp := log_pos ha
  filter_upwards [h (log a / 3) (by positivity), eventually_gt_atTop 0] with n hn hn'
  refine region hn hn' ?_
  have e : 1 - (H - log a / 3) + (R + log a / 3) < 1 - H + R + log a := by linarith
  apply lt_of_lt_of_le (exp_lt_exp.mpr e)
  rw [exp_add, exp_log (by linarith : 0 < a)]
  exact mul_le_mul_of_nonneg_right hD (by linarith)

end Translate

end BrightABC
