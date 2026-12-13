module

/- A finite, quantitative separation between ordinary and regularized
cost in the long-mask example. All ranks are embedded in the reals.
The two rank-sum hypotheses come from the vertical flattening and the
auxiliary LT matrix witness. -/

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace ABCHeight.CutDual

@[expose] public section

private theorem finite_term {α η h v m N : ℝ} (ha : 0 ≤ α) (he : 0 ≤ η)
    (hs : α+η = 1) (hm : 1 ≤ m) (hh : 1 ≤ h) (hv : 1 ≤ v) (hn : v ≤ N) :
    (m^α - η/N^α)*min (h/m) v + (η/N^α)*v ≤ h^α*v^η := by
  have hm' : 0 < m := by linarith
  have hh' : 0 < h := by linarith
  have hv' : 0 < v := by linarith
  have hn' : 0 < N := by linarith
  rcases le_total (h/m) v with h₁|h₂
  · rw [min_eq_left h₁]
    let B := h^α/v^α
    have hb : 1/N^α ≤ B := div_le_div₀
      (by positivity) (Real.one_le_rpow hh ha) (by positivity) (Real.rpow_le_rpow hv'.le hn ha)
    have h₃ : B*v = h^α*v^η := by
      conv_lhs => rhs; rw [← Real.rpow_one v,← hs,Real.rpow_add hv']
      dsimp [B]
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have h₄ : B*(v^α*(h/m)^η) = m^α*(h/m) := by
      dsimp [B]
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      nth_rw 1 [show h = m*(h/m) by rw [mul_div_cancel₀ h hm'.ne']]
      rw [Real.mul_rpow hm'.le (by positivity),mul_assoc,
        ← Real.rpow_add (by positivity),hs,Real.rpow_one]
    have hy := Real.geom_mean_le_arith_mean2_weighted ha he hv'.le
      (div_nonneg hh'.le hm'.le) hs
    have hy' := mul_le_mul_of_nonneg_left hy (show 0 ≤ B by dsimp [B];positivity)
    have hc := mul_le_mul_of_nonneg_right hb (mul_nonneg he (sub_nonneg.mpr h₁))
    rw [h₄] at hy'
    rw [← h₃]
    rw [show α*v = (1-η)*v by linear_combination v*hs] at hy'
    linear_combination hy' + hc
  · rw [min_eq_right h₂]
    have hvh : m*v ≤ h := by simpa [mul_comm] using (le_div_iff₀ hm').mp h₂
    have hp := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hvh ha)
      (Real.rpow_nonneg hv'.le η)
    rw [Real.mul_rpow hm'.le hv'.le,mul_assoc,← Real.rpow_add hv',hs,Real.rpow_one] at hp
    linarith

theorem finite_gap {ι : Type} (I : Finset ι) (h v : ι → ℝ)
    {α η m D N : ℝ} (ha : 0 ≤ α) (he : 0 ≤ η) (hs : α+η = 1) (hm : 1 ≤ m) (hb : 1 ≤ N)
    (hh : ∀ i ∈ I, 1 ≤ h i) (hv : ∀ i ∈ I, 1 ≤ v i)
    (hn : ∀ i ∈ I, v i ≤ N)
    (hw : D ≤ ∑ i ∈ I, min (h i/m) (v i))
    (hr : N ≤ ∑ i ∈ I, v i) :
    m^α*D + η/N^α*(N-D) ≤ ∑ i ∈ I, h i^α*v i^η := by
  have hp := Real.one_le_rpow hb ha
  have hc : η/N^α ≤ m^α :=
    le_trans ((div_le_iff₀ (by linarith)).mpr (by linarith : η ≤ 1*N^α))
      (Real.one_le_rpow hm ha)
  have hc' : 0 ≤ η/N^α := by positivity
  have hl := add_le_add (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hc))
    (mul_le_mul_of_nonneg_left hr hc')
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib] at hl
  have hsum := hl.trans (Finset.sum_le_sum fun i hi ↦
    finite_term ha he hs hm (hh i hi) (hv i hi) (hn i hi))
  linarith

private theorem scale_gap {α η X Y D : ℝ} (ha : 0 ≤ α) (he : 0 ≤ η) (hs : α+η = 1)
    (hx : 0 < X) (h : X ≤ Y) (hd : 0 ≤ D) :
    η/X^α*(X-D) ≤ η/Y^α*(Y-D) := by
  have hy := hx.trans_le h
  have hh (Z : ℝ) (hz : 0 < Z) : η/Z^α*(Z-D) = η*Z^η-η*D/Z^α := by
    conv_lhs => rhs; lhs; rw [← Real.rpow_one Z,← hs,Real.rpow_add hz]
    rw [mul_sub,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [hh X hx,hh Y hy]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h he) he)
    (div_le_div₀ (mul_nonneg he hd) le_rfl (by positivity) (Real.rpow_le_rpow hx.le h ha))

/-- The sum of the vertical ranks supplies its own upper bound on
the individual ranks. Passing to the prescribed lower bound mD on
the sum strengthens the conclusion. -/
theorem finite_actual {ι : Type} (I : Finset ι) (h v : ι → ℝ)
    {α η m D : ℝ} (ha : 0 ≤ α) (he : 0 ≤ η) (hs : α+η = 1) (hm : 1 ≤ m) (hd : 1 ≤ D)
    (hh : ∀ i ∈ I, 1 ≤ h i) (hv : ∀ i ∈ I, 1 ≤ v i)
    (hw : D ≤ ∑ i ∈ I, min (h i/m) (v i))
    (hr : m*D ≤ ∑ i ∈ I, v i) :
    m^α*D + η/(m*D)^α*(m*D-D) ≤ ∑ i ∈ I, h i^α*v i^η := by
  have ht := one_le_mul_of_one_le_of_one_le hm hd
  have hn : ∀ i ∈ I, v i ≤ ∑ j ∈ I, v j :=
    fun _ hi ↦ Finset.single_le_sum (fun j hj ↦ zero_le_one.trans (hv j hj)) hi
  have hb := finite_gap I h v ha he hs hm (ht.trans hr) hh hv hn hw le_rfl
  exact le_trans (add_le_add_right
    (scale_gap ha he hs (zero_lt_one.trans_le ht) hr (zero_le_one.trans hd)) _) hb

end
end ABCHeight.CutDual

#print axioms ABCHeight.CutDual.finite_actual
