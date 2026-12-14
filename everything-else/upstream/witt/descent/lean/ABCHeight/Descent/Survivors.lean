import ABCHeight.Descent.Escape
import ABCHeight.Descent.Mass
import ABCHeight.Descent.ScalarFactors

/-!
# Surviving coefficients on the diagonal and at infinity
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

universe u v

variable {F : Type u} {σ : Type v} [CommRing F] [IsDomain F]

lemma below_peak {w : σ → ℕ} {P : ZP σ F} {μ b n : ℕ}
    {Q : Polynomial (MP σ F[X])}
    (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {d : σ →₀ ℕ} {c : F[X]} (hd : d ∈ (eval (MvPolynomial.C c) Q).support) :
    d.degree + μ ≤ mass P := by
  by_contra ht
  have hz : ∀ j, (0 : F[X]) ∣ ((family (layer w μ P)).coeff j).coeff d := by
    intro j
    rw [zero_dvd_iff]
    ext l
    rw [coeff_zero]
    exact not_ne_iff.mp (fun hn => ht (degree_layer w hn))
  exact MvPolynomial.mem_support_iff.mp hd (zero_dvd_iff.mp (factor_eval_dvd h hz c))

omit [IsDomain F] in
lemma node_survives {H : ZP σ F[X]} {b n : ℕ} {Q : Polynomial (MP σ F[X])}
    (h : family H = X^b*(X-C (MvPolynomial.C X))^n*Q)
    {d : σ →₀ ℕ} (hd : d ∈ (eval (MvPolynomial.C X) Q).support) :
    (d.optionElim (((eval (MvPolynomial.C X) Q).coeff d).natDegree+b)).optionElim n ∈
      (atNode H).support := by
  rw [MvPolynomial.mem_support_iff,← family_coeff,family_node,coeff_map,unpack_coeff,h,
    diag_coeff,← map_pow,MvPolynomial.coeff_C_mul,mul_comm,coeff_mul_X_pow,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd)

theorem diagonal_survivor {w : σ → ℕ} (hw : Function.Injective w)
    {P : ZP σ F} {b n : ℕ} {Q : Polynomial (MP σ F[X])}
    (h : family (peak w (pack P)) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    (hne : eval (MvPolynomial.C X) Q ≠ 0) (hs : Strong (mass P) P) :
    ∃ (d : σ →₀ ℕ) (l : ℕ),
      (d.optionElim l).optionElim n ∈ (atNode (peak w (pack P))).support ∧
      d.degree + width w P ≤ mass P ∧ b+2*(mass P-width w P) ≤ l := by
  let A := eval (MvPolynomial.C X) Q
  have hi : FixedAt w X A := by
    have hu := (quotient_fixed h).map (evalRingHom X)
    rw [scalar_eval_poly,coe_evalRingHom,eval_X] at hu
    exact hu
  obtain ⟨d,hd⟩ := MvPolynomial.support_nonempty.mpr hne
  have hc : ∀ j ∈ A.support, j.degree = d.degree →
      X^(2*(mass P-width w P-d.degree)) ∣ A.coeff j := by
    intro j _ hj
    rw [← hj]
    exact factor_eval_dvd h (strong_layer w (μ:=width w P) hs j) X
  obtain ⟨e,he,hq,hl⟩ := escape hw hi hd hc
  refine ⟨e,_,node_survives h he,below_peak (μ:=width w P) (P:=P) h he,?_⟩
  change b + 2*(mass P-width w P) ≤ (A.coeff e).natDegree + b
  omega

lemma z_limit {w : σ → ℕ} {r μ : ℕ} {P : ZP σ F}
    (hr : InRange w ((r:ℝ)+2) P) (d : σ →₀ ℕ) :
    (scalar d (family (layer w μ P))).natDegree ≤ r*μ := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [scalar_coeff]
  ext l
  rw [coeff_zero]
  exact not_ne_iff.mp (fun hn => Nat.not_le.mpr hj (z_layer w hr hn))

theorem transverse_limit {w : σ → ℕ} (hw : Function.Injective w)
    {P : ZP σ F} {r b n : ℕ} {Q : Polynomial (MP σ F[X])}
    (h : family (peak w (pack P)) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    (hne : Q.coeff 0 ≠ 0) (hr : InRange w ((r:ℝ)+2) P) :
    b+n+2*(Q.coeff 0).totalDegree ≤ r*width w P := by
  obtain ⟨d,hd,hq⟩ := mass_witness hne
  have hd' : d ∈ (extrude Q).support := by
    rw [MvPolynomial.mem_support_iff,extrude_coeff]
    exact fun hz => MvPolynomial.mem_support_iff.mp hd
      ((scalar_coeff d Q 0).symm.trans (by rw [hz,coeff_zero]))
  obtain ⟨e,he,_,hl⟩ := escape hw (quotient_fixed h) hd' (m:=0) (by simp)
  have ht := z_limit (μ:=width w P) hr e
  rw [MvPolynomial.mem_support_iff,extrude_coeff] at he
  rw [extrude_coeff,hq,zero_add] at hl
  rw [layer_peak,scalar_factor h,
    natDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _))) he,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X_pow,natDegree_pow,natDegree_X_sub_C,mul_one] at ht
  exact (Nat.add_le_add_left hl _).trans ht

end ABCHeight.Descent.Tangent
