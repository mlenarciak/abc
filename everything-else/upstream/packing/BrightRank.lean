import Mathlib
open scoped Matrix BigOperators
open Matrix
noncomputable section
namespace BrightABC.Rank
variable {W : Type} [Fintype W] {K G : Matrix W W ℝ} {ε C : ℝ}

lemma trace_square (hK : K.IsHermitian) [DecidableEq W] :
    ∑ i, ∑ j, (K i j) ^ 2 = ∑ i, (hK.eigenvalues i) ^ 2 := by
  calc
    _ = Matrix.trace (K * K) := by
      rw [Matrix.trace]
      apply Finset.sum_congr rfl
      intro i _
      rw [diag_apply, mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      have e : K j i = K i j := by
        simpa using congrArg (fun (A : Matrix W W ℝ) => A i j) hK.eq
      rw [e, pow_two]
    _ = _ := by
      have he := hK.spectral_theorem
      rw [show K * K =
          (Unitary.conjStarAlgAut ℝ _ hK.eigenvectorUnitary)
            (diagonal (RCLike.ofReal ∘ hK.eigenvalues) *
              diagonal (RCLike.ofReal ∘ hK.eigenvalues)) from by
          rw [map_mul, ← he]]
      rw [diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
      simp [pow_two]

theorem trace_bound (hK : K.IsHermitian) :
    K.trace ^ 2 ≤ (K.rank : ℝ) * (∑ i, ∑ j, (K i j) ^ 2) := by
  classical
  rw [hK.trace_eq_sum_eigenvalues, trace_square hK, hK.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
  have e (x : ℝ) : (if x = 0 then 0 else x) = x := by split <;> simp_all
  have f (x : ℝ) : (if x = 0 then 0 else x^2) = x^2 := by split <;> simp_all
  simpa [Finset.sum_filter, e, f] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter fun i => hK.eigenvalues i ≠ 0)
      (fun _ => (1 : ℝ)) hK.eigenvalues

lemma mass_bound (hs : (G - ε • (K ⊙ K)).PosSemidef)
    (hg : ∀ i, G i i ≤ C) (ho : ∀ i j, i ≠ j → G i j ≤ 0) :
    ε * (∑ i, ∑ j, (K i j) ^ 2) ≤ (Fintype.card W : ℝ) * C := by
  classical
  have hh := hs.dotProduct_mulVec_nonneg fun _ => 1
  simp [dotProduct, mulVec, hadamard_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← pow_two] at hh
  apply hh.trans
  calc
    _ ≤ ∑ i, ∑ j : W, if i = j then C else (0 : ℝ) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        split_ifs with h
        · subst j; exact hg i
        · exact ho i j h
    _ = _ := by simp

/-- The diagonal bound charges the rank of one copy of the PSD kernel. -/
theorem code_size (hε : 0 < ε) (hK : K.IsHermitian) (hD : ∀ i, K i i = 1)
    (hs : (G - ε • (K ⊙ K)).PosSemidef)
    (hg : ∀ i, G i i ≤ C) (ho : ∀ i j, i ≠ j → G i j ≤ 0) :
    ε * Fintype.card W ≤ C * K.rank := by
  rcases isEmpty_or_nonempty W with h | h
  · have hr : K.rank = 0 := Nat.eq_zero_of_le_zero (by simpa using K.rank_le_card_width)
    simp [hr]
  have ht := trace_bound hK
  rw [show K.trace = (Fintype.card W : ℝ) by simp [Matrix.trace, diag_apply, hD]] at ht
  have hm := mass_bound hs hg ho
  have hn : (0 : ℝ) < Fintype.card W := by positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ = ε * (Fintype.card W : ℝ) ^ 2 := by ring
    _ ≤ ε * (K.rank * (∑ i, ∑ j, (K i j) ^ 2)) := by gcongr
    _ = (K.rank : ℝ) * (ε * (∑ i, ∑ j, (K i j) ^ 2)) := by ring
    _ ≤ K.rank * ((Fintype.card W : ℝ) * C) := by gcongr
    _ = _ := by ring

end BrightABC.Rank
