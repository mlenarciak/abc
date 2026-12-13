import BrightLogisticKernel

/-!
# A dimension-free local code bound and the packing rate 2/e

The finite positive semidefinite estimate is the elementary Rankin
argument. In this application there are no projected blocks.
-/

noncomputable section
open Real MeasureTheory Filter Topology

namespace BrightABC

theorem rankin {W : Type} [Fintype W] {B : Matrix W W ℝ} {ε L : ℝ}
    (hB : B.PosSemidef) (hd : ∀ x, B x x ≤ L)
    (ho : ∀ x y, x ≠ y → ε + B x y ≤ 0) (hε : 0 < ε) (hL : 0 ≤ L) :
    (Fintype.card W : ℝ) ≤ (ε + L) / ε := by
  classical
  have hs : 0 ≤ ∑ x, ∑ y, B x y := by
    simpa [dotProduct, Matrix.mulVec] using
      hB.dotProduct_mulVec_nonneg (fun _ => 1)
  have he (x : W) : ∑ y, (ε + B x y) ≤ ε + L := by
    calc
      _ ≤ ∑ y, if x = y then ε + L else 0 := by
        apply Finset.sum_le_sum
        intro y _
        by_cases h : x = y
        · subst y
          simpa using hd x
        simpa [h] using ho x y h
      _ = ε + L := by simp
  by_cases hn : Fintype.card W = 0
  · rw [hn, Nat.cast_zero]; positivity
  have hp : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hu
  rw [le_div_iff₀ hε]
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem BlockBound.empty {J : Type} [Fintype J] [IsEmpty J]
    (Y : J → ℝ → ℝ) (ρ : J → ℝ) :
    BlockBound Y ρ 0 := by
  intro w _ ε L δ hε hL hδ
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((ε + L) / ε / δ))] with n hn
  intro I W _ _ hI z B _ hB hd ho
  have he : ∀ x y, x ≠ y → ε + B x y ≤ 0 := by simpa using ho
  refine (rankin hB hd he hε hL.le).trans ?_
  rw [zero_add]
  exact ((div_le_iff₀ hδ).mp hn).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

namespace Logistic

def q : Projection Empty where
  G := F
  code := id
  Y j := nomatch j
  g j := nomatch j

theorem orthogonal : q.Orthogonal where
  phi_sq t := (half_line t).1
  g_sq j := nomatch j
  norm i := nomatch i
  coeff j := nomatch j

def d : Chart Empty := q.chart p 2 1 (fun _ => 0)

theorem valid : d.Valid :=
  orthogonal.valid density information energy_test (fun j => nomatch j)
    (fun j => nomatch j) zero_le_one

theorem entropy : EntropyInput (2 - log 2) 0 := by
  let ρ := fun (_ : Empty) => (0 : ℝ)
  have hc : d.cost ρ = 2 := by simp [Chart.cost, d, Projection.chart]
  have h := valid.entropy_rescaled (BlockBound.empty d.Y ρ) (by rw [hc]; norm_num)
  rw [hc] at h
  exact h

theorem packing : DensityInput (2 / exp 1) := by
  apply entropy.density
  rw [show 1 - (2 - log 2) + 0 = log 2 - 1 by ring, exp_sub,
    exp_log (by norm_num : (0 : ℝ) < 2)]

theorem family (h : PrimeCountInput) : Family (exp 1) := by
  simpa only [div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)] using
    packing.family (by positivity) h

end Logistic

end BrightABC
