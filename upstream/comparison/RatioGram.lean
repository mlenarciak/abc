module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! A logarithmic determinant estimate from Frobenius energy.
All entries may be complex. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

def energy (X : Matrix n n ℂ) : ℝ := ∑ j, ∑ i, ‖X i j‖^2

omit [DecidableEq n] in
lemma column_energy (X : Matrix n n ℂ) (j : n) :
    (↑(∑ i, ‖X i j‖^2):ℂ) = (Xᴴ * X) j j := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.conj_mul']

omit [DecidableEq n] in
lemma energy_trace (X : Matrix n n ℂ) :
    (↑(energy X):ℂ) = (Xᴴ * X).trace := by
  rw [energy,Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => column_energy X j

lemma energy_unitary (X : Matrix n n ℂ) (O : Matrix.unitaryGroup n ℂ) :
    energy (X * (O:Matrix n n ℂ)) = energy X := by
  apply Complex.ofReal_injective
  rw [energy_trace,energy_trace,conjTranspose_mul,← Matrix.mul_assoc,
      trace_mul_cycle]
  simp [← Matrix.mul_assoc,← star_eq_conjTranspose]

omit [DecidableEq n] in
lemma energy_le {b : ℝ} (X : Matrix n n ℂ) (h : ∀ i j, ‖X i j‖ ≤ exp b) :
    energy X ≤ (Fintype.card n:ℝ)^2 * (exp b)^2 := by
  refine le_trans (b := ∑ _j : n, ∑ _i : n, (exp b)^2) ?_ ?_
  · exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)

lemma gram_log {B : ℝ} (hB : 0 < B) (X : Matrix n n ℂ)
    (hx : X.det ≠ 0) (he : energy X ≤ Fintype.card n * B) :
    2 * log ‖X.det‖ ≤ (Fintype.card n:ℝ) * log B := by
  let h := Matrix.isHermitian_conjTranspose_mul_self X
  have ht : ∑ i, h.eigenvalues i ≤ Fintype.card n * B := by
    refine le_trans (le_of_eq ?_) he
    apply Complex.ofReal_injective
    rw [energy_trace,h.trace_eq_sum_eigenvalues]
    simp
  have hd : ∏ i, h.eigenvalues i = ‖X.det‖^2 := by
    apply Complex.ofReal_injective
    have hh := h.det_eq_prod_eigenvalues
    rw [det_mul,det_conjTranspose,Complex.star_def,Complex.conj_mul'] at hh
    simpa using hh.symm
  have hn : ∀ i ∈ (univ:Finset n), h.eigenvalues i ≠ 0 :=
    prod_ne_zero_iff.mp (by rw [hd]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  have hb (i : n) (hi : i ∈ (univ:Finset n)) :
      log (h.eigenvalues i) - log B ≤ h.eigenvalues i / B - 1 := by
    rw [← log_div (hn i hi) hB.ne']
    exact log_le_sub_one_of_pos (div_pos
      (lt_of_le_of_ne (Matrix.eigenvalues_conjTranspose_mul_self_nonneg X i)
        (hn i hi).symm) hB)
  have he' := sum_le_sum hb
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← sum_div,← log_prod hn,hd,log_pow] at he'
  push_cast at he'
  linarith only [he',(div_le_iff₀ hB).mpr ht]

#print axioms gram_log
end ABCHeight.Ratio
