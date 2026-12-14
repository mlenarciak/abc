import ABCHeight.Interpolation.DegreeBounds

/-! # The sharp two-degree theorem with an independent variable B -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K]

/-- Coefficients of H(t)/(1-Bt), with constant term one. -/
def bPartial : Option ℕ → BPoly K
  | none => X none
  | some i => X none ^ (i+1) + ∑ j ∈ range (i+1), X (some j) * X none ^ (i-j)

lemma bPartial_homogeneous (j : Option ℕ) :
    IsWeightedHomogeneous bWeight (bPartial (K:=K) j) (bWeight j) := by
  cases j with
  | none => exact isWeightedHomogeneous_X _ _ none
  | some i =>
    rw [bPartial]
    apply IsWeightedHomogeneous.add
    · simpa [bWeight, bWeights] using (isWeightedHomogeneous_X K bWeight none).pow (i+1)
    refine IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
    have he : bWeight (some i) = bWeight (some j) + (i-j) • bWeight none := by
      have := mem_range.mp hj
      simp only [bWeight, bWeights, Option.elim_some, Option.elim_none, smul_eq_mul, mul_one]
      omega
    rw [he]
    exact (isWeightedHomogeneous_X K _ _).mul ((isWeightedHomogeneous_X K _ _).pow _)

lemma bPartial_atOne (P : BPoly K) :
    atOne (aeval (bPartial (K:=K)) P) = aeval partialSums (atOne P) := by
  exact atOne_eval _ _ _ (by simp [atOne, bPartial])
    (by simp [atOne, partialSums, bPartial])

/-- Sharp interpolation inequality over any commutative ring
for the coefficients of H(t) and H(t)/(1-Bt). -/
theorem sharp_degree (P : BPoly K) {r L D₀ D₁ : ℕ}
    (hr : 1 ≤ r) (hn : P ≠ 0) (hs : bUses r P)
    (hh : IsWeightedHomogeneous bWeight P L) (hb : degreeOf none P ≤ D₀)
    (ht : degreeOf none (aeval (bPartial (K:=K)) P) ≤ D₁) :
    L ≤ r*(D₀ + D₁) := by
  refine sharp_interpolation _ hr (atOne_ne hn hh) (atOne_uses hs)
    (fun _ hd => (atOne_band hh hb hd).1)
    (fun _ hd => (atOne_band hh hb hd).2) ?_
  intro e he
  rw [← bPartial_atOne] at he
  exact (atOne_band (homogeneous_eval hh _ bPartial_homogeneous) ht he).2

end ABCHeight.Interpolation
