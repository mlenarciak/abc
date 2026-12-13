import DeterminantApproximation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
Arithmetic used to count triples at fixed exponent vectors. An integral
low-rank approximation gives the determinant bound. The remaining lemmas
concern derivatives of two monomials, in the residue field and at an
integer point.
-/

namespace FixedExponentCount

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_bound (M : Matrix ι ι ℤ) (B : ℕ)
    (hb : ∀ i j, (M i j).natAbs ≤ B) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  rw [det_apply]
  apply le_trans (Int.natAbs_sum_le _ _)
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, ∏ _ : ι, B := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
      change f (∏ i, M (σ i) i) ≤ _
      rw [map_prod]
      apply Finset.prod_le_prod'
      exact fun i _ => hb _ _
    _ = _ := by simp [Fintype.card_perm]

/-- At each solution in the same residue class, a truncation of the
implicit-function expansion factors through at most r monomials. This
criterion uses integer representatives for both factors modulo p^k. -/
theorem local_determinant (M : Matrix ι ι ℤ) (r p k B : ℕ)
    (A : Matrix ι (Fin r) ℤ) (C : Matrix (Fin r) ι ℤ)
    (ht : ∀ i j, (p : ℤ)^k ∣ M i j - (A * C) i j)
    (hb : ∀ i j, (M i j).natAbs ≤ B)
    (hs : (Fintype.card ι).factorial * B ^ Fintype.card ι <
      p ^ ((Fintype.card ι - r) * k)) : M.det = 0 := by
  let f := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  have hr : (f.mapMatrix (A * C)).rank ≤ r := by
    change ((A * C).map f).rank ≤ r
    rw [Matrix.map_mul]
    apply le_trans (Matrix.rank_mul_le_left _ _)
    simpa using Matrix.rank_le_card_width (A.map f)
  have he := DeterminantApproximation.rank_saving f hf M (A * C) (Ideal.span {(p : ℤ)}) k r hr
    (by simpa only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using ht)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at he
  exact Int.natAbs_eq_zero.mp
    (Nat.eq_zero_of_dvd_of_lt he (lt_of_le_of_lt (det_bound M B hb) hs))

/-- If the logarithmic derivatives of the two monomials cancel,
the reduced pair must already be small. -/
theorem gradient_nonzero {a b H : ℕ} (ha : 0 < a)
    (hc : Nat.Coprime a b) (hlarge : 2*H < a+b)
    (A B : ℤ) (hA : A ≠ 0) (h₁ : A.natAbs ≤ H) (h₂ : B.natAbs ≤ H) :
    (a : ℤ)*A+(b : ℤ)*B ≠ 0 := by
  intro he
  have eq : a * A.natAbs = b * B.natAbs := by
    have hi := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left he)
    simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] using hi
  have hd : b ∣ A.natAbs := hc.symm.dvd_of_dvd_mul_left
    (by rw [eq]; exact dvd_mul_right _ _)
  have hd' : a ∣ B.natAbs := hc.dvd_of_dvd_mul_left
    (by rw [← eq]; exact dvd_mul_right _ _)
  have hp : 0 < A.natAbs := Int.natAbs_pos.mpr hA
  have hq : 0 < B.natAbs := by
    by_contra! h
    have heq : B.natAbs = 0 := by omega
    rw [heq, Nat.mul_zero] at eq
    exact (Nat.mul_pos ha hp).ne' eq
  have h₃ := Nat.le_of_dvd hp hd
  have h₄ := Nat.le_of_dvd hq hd'
  omega

variable {K : Type*} [Field K]

/-- At a prime avoiding a two-row minor the sum differential is nonzero. -/
theorem pivot (u v A B C D : K) (hu : u ≠ 0) (hm : A*D - C*B ≠ 0) :
    u*A + v*B ≠ 0 ∨ u*C + v*D ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hu hm
  calc
    _ = (u*A + v*B)*D - (u*C + v*D)*B := by ring
    _ = 0 := by rw [h.1, h.2, zero_mul, zero_mul, sub_zero]

/-- With dependent columns the first differential vanishes in a direction
where the sum differential vanishes, provided the latter is nonzero
in some ambient direction. -/
theorem critical (u v A B C D : K) (hm : A*D - C*B = 0)
    (h : u*A + v*B ≠ 0) (ht : u*C + v*D = 0) : C = 0 := by
  apply (mul_eq_zero.mp (show (u*A+v*B)*C = 0 by
    calc
      _ = A * (u*C + v*D) - v * (A*D - C*B) := by ring
      _ = 0 := by rw [hm, ht, mul_zero, mul_zero, sub_zero])).resolve_left h

end FixedExponentCount

#print axioms FixedExponentCount.local_determinant
#print axioms FixedExponentCount.gradient_nonzero
#print axioms FixedExponentCount.pivot
#print axioms FixedExponentCount.critical
