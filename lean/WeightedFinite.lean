import WeightedDefs

namespace WeightedABC

theorem pointwise_iff_finite : Pointwise ↔ FiniteExceptions := by
  constructor
  · intro h ε hε
    have hd : 0 < ε / 2 := half_pos hε
    obtain ⟨C, hC, bound⟩ := h (ε / 2) hd
    obtain ⟨N, hN⟩ := exists_nat_gt (C ^ (ε / 2)⁻¹)
    refine ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset ?_
    rintro ⟨r, s⟩ ⟨ha, he⟩
    change W r s < (r : ℝ) ^ (4 - ε) at he
    have hr : 0 < (r : ℝ) := by exact_mod_cast lt_trans ha.1 ha.2.1
    have hsplit : (r : ℝ) ^ (4 - ε) * (r : ℝ) ^ (ε / 2) =
        (r : ℝ) ^ (4 - ε / 2) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    have hm : (r : ℝ) ^ (4 - ε) * (r : ℝ) ^ (ε / 2) <
        (r : ℝ) ^ (4 - ε) * C := by
      rw [hsplit, mul_comm _ C]
      exact lt_of_le_of_lt (bound r s ha) (mul_lt_mul_of_pos_left he hC)
    have hpow := lt_of_mul_lt_mul_left hm (Real.rpow_nonneg hr.le _)
    have hreal := (Real.lt_rpow_inv_iff_of_pos hr.le hC.le hd).2 hpow
    have hn : r < N := by exact_mod_cast lt_trans hreal hN
    exact ⟨hn, lt_trans ha.2.1 hn⟩
  · intro h ε hε
    let bad := {x : ℕ × ℕ | Allowed x.1 x.2 ∧ W x.1 x.2 < (x.1 : ℝ) ^ (4 - ε)}
    let ratio := fun x : ℕ × ℕ => (x.1 : ℝ) ^ (4 - ε) / W x.1 x.2
    have hb : bad.Finite := h ε hε
    obtain ⟨M, hM⟩ := (hb.image ratio).bddAbove
    refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro r s ha
    have hw := weight_pos ha
    by_cases he : W r s < (r : ℝ) ^ (4 - ε)
    · apply (div_le_iff₀ hw).1
      exact le_trans (hM ⟨(r, s), ⟨ha, he⟩, rfl⟩) (le_max_right _ _)
    · calc
        (r : ℝ) ^ (4 - ε) ≤ W r s := le_of_not_gt he
        _ = 1 * W r s := (one_mul _).symm
        _ ≤ max 1 M * W r s := mul_le_mul_of_nonneg_right (le_max_left _ _) hw.le

end WeightedABC

#print axioms WeightedABC.pointwise_iff_finite
