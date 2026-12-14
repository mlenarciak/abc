import ABCHeight.Descent.Drop

/-!
# Exact division at two distinct nodes over an integral domain
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {K : Type*} [CommRing K] [IsDomain K]

lemma two_nodes {A : K[X]} (ha : A ≠ 0) {B : K} (hb : B ≠ 0) :
    ∃ Q : K[X], A = X^(rootMultiplicity 0 A) * (X-C B)^(rootMultiplicity B A) * Q ∧
      Q.coeff 0 ≠ 0 ∧ eval B Q ≠ 0 := by
  obtain ⟨U,hu,h0⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A ha 0
  rw [map_zero, sub_zero] at hu
  rw [dvd_iff_isRoot, IsRoot.def] at h0
  have hn : U ≠ 0 := fun h => h0 (by rw [h, eval_zero])
  obtain ⟨Q,hQ,hB⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd U hn B
  rw [dvd_iff_isRoot, IsRoot.def] at hB
  have hm : rootMultiplicity B A = rootMultiplicity B U := by
    have hu0 : X^(rootMultiplicity 0 A)*U ≠ 0 := hu ▸ ha
    have hz : ¬(X^(rootMultiplicity 0 A) : K[X]).IsRoot B := by
      rw [IsRoot.def,eval_pow,eval_X]
      exact pow_ne_zero _ hb
    exact (congrArg (rootMultiplicity B) hu).trans
      ((rootMultiplicity_mul hu0).trans (by rw [rootMultiplicity_eq_zero hz,zero_add]))
  refine ⟨Q,hu.trans ?_, ?_, hB⟩
  · rw [hQ, mul_assoc, hm]
  intro hz
  rw [coeff_zero_eq_eval_zero] at hz
  apply h0
  rw [hQ,eval_mul,hz,mul_zero]

/-- At every step the quotient exists and has exact orders at both
nodes. The least surviving coefficient is nonzero and comes by
renaming a polynomial on the remaining consecutive slots. -/
theorem descent {P : MP ℕ K} (hp : P ≠ 0) (k : ℕ) {B : K} (hb : B ≠ 0) :
    let A := family (peak (k+·) P)
    let B' : MP ℕ K := MvPolynomial.C B
    ∃ (Q : Polynomial (MP ℕ K)) (P' : MP ℕ K),
      A = X^(rootMultiplicity 0 A) * (X-C B')^(rootMultiplicity B' A) * Q ∧
      eval B' Q ≠ 0 ∧ P' ≠ 0 ∧ Q.coeff 0 = MvPolynomial.rename (2+·) P' := by
  dsimp only
  have hb' : (MvPolynomial.C B : MP ℕ K) ≠ 0 := by simpa
  obtain ⟨Q,hQ,h0,hB⟩ := two_nodes (family_peak_ne (k+·) hp) hb'
  have he := drop_two P k _ _ B hQ
  refine ⟨Q,MvPolynomial.rename (·-2) (Q.coeff 0),hQ,hB,?_,he.symm⟩
  exact fun h => h0 (he.symm.trans (by rw [h,map_zero]))

end ABCHeight.Descent.Tangent
