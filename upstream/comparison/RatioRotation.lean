module

public import RatioGram
import Mathlib.Tactic.LinearCombination

/-! A unitary change with all but d columns in the kernel. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset
open scoped ComplexOrder ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma unitary_det (O : Matrix.unitaryGroup n ℂ) : ‖(O:Matrix n n ℂ).det‖ = 1 := by
  have hh := congrArg Matrix.det (Unitary.coe_star_mul_self O)
  rw [det_mul,star_eq_conjTranspose,det_conjTranspose,det_one,Complex.star_def,Complex.conj_mul'] at hh
  have hs : ‖(O:Matrix n n ℂ).det‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa using hh
  exact (sq_eq_one_iff.mp hs).resolve_right (by
    linarith only [norm_nonneg (O:Matrix n n ℂ).det])

theorem choose_rotation (Y : Matrix n n ℂ) {d : ℕ} (hy : Y.rank ≤ d) (hd : d ≤ Fintype.card n) :
    ∃ (O : Matrix.unitaryGroup n ℂ) (S : Finset n),
      S.card = d ∧ ∀ j ∉ S, ∀ i, (Y * (O:Matrix n n ℂ)) i j = 0 := by
  let h := Matrix.isHermitian_conjTranspose_mul_self Y
  let O := h.eigenvectorUnitary
  let U := (O:Matrix n n ℂ)
  let T := univ.filter (fun i => h.eigenvalues i ≠ 0)
  have hc : T.card ≤ d := by
    rw [← rank_conjTranspose_mul_self Y,h.rank_eq_card_non_zero_eigs,Fintype.card_subtype] at hy
    exact hy
  obtain ⟨S,hS,_,hs⟩ := exists_subsuperset_card_eq (subset_univ T) hc
    (by simpa using hd : d ≤ (univ:Finset n).card)
  refine ⟨O,S,hs,?_⟩
  intro j hj i
  have he : h.eigenvalues j = 0 := by
    by_contra hn
    exact hj (hS (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hg : (Y * U)ᴴ * (Y * U) = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [← h.conjStarAlgAut_star_eigenvectorUnitary,Unitary.conjStarAlgAut_apply,
      Unitary.coe_star,star_star,star_eq_conjTranspose,conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have hz : (∑ k, ‖(Y * U) k j‖^2) = 0 := by
    apply Complex.ofReal_injective
    rw [column_energy,hg,diagonal_apply_eq,Function.comp_apply,he]
    simp
  have ht := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz i (mem_univ _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

#print axioms choose_rotation
end ABCHeight.Ratio
