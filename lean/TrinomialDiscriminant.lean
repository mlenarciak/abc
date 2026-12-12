import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
The resultant and the monic discriminant in the trinomial construction.
Here n is the degree minus one, w is the inverse of A*x.
-/

open Polynomial
namespace TrinomialCover

noncomputable section

variable {F : Type*} [Field F]

/-- The reciprocal parameter is w = (A*x)⁻¹ in the arithmetic application. -/
def cover (n : ℕ) (w x : F) : F[X] :=
  X ^ (n + 1) + C (((n : F) + 1) * w) * X - C (n * w * x)

theorem cover_decomposition (n : ℕ) (w x : F) :
    cover n w x = C (n * w) * (X - C x) + (X ^ n + C w) * X := by
  simp only [cover, pow_succ, map_add, map_one, map_mul, map_natCast]
  ring

theorem cover_derivative (n : ℕ) (w x : F) :
    derivative (cover n w x) = C ((n : F) + 1) * (X ^ n + C w) := by
  simp only [cover, derivative_sub, derivative_add, derivative_X_pow,
    derivative_C_mul, derivative_X, derivative_C, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel, mul_one, sub_zero]
  rw [map_mul, mul_add]

theorem cover_degree {n : ℕ} (hn : 0 < n) (w x : F) :
    (cover n w x).natDegree = n + 1 ∧ (cover n w x).Monic := by
  let p : F[X] := C (n * w) * (X - C x)
  let q : F[X] := (X ^ n + C w) * X
  have hp : p.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  have hm : q.Monic := (monic_X_pow_add_C w hn.ne').mul monic_X
  have hq : q.natDegree = n + 1 := by
    unfold q
    rw [natDegree_mul (monic_X_pow_add_C w hn.ne').ne_zero X_ne_zero,
        natDegree_X_pow_add_C, natDegree_X]
  have hlt : p.natDegree < q.natDegree := by omega
  have hd : p.degree < q.degree := degree_lt_degree hlt
  rw [cover_decomposition, add_comm]
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt hlt).trans hq, hm.add_of_left hd⟩

theorem cover_resultant {n : ℕ} (hn : 0 < n) (w x : F) :
    resultant (cover n w x) (derivative (cover n w x)) (n + 1) n =
      ((n : F) + 1) ^ (n + 1) * (n * w) ^ n * (-1) ^ (n * n) * (x ^ n + w) := by
  have hg : (X ^ n + C w).natDegree ≤ n := natDegree_X_pow_add_C.le
  have hg1 : (X ^ n + C w).coeff n = 1 := by
    rw [coeff_add, coeff_X_pow_self, coeff_C_of_ne_zero hn.ne', add_zero]
  have hx : (X : F[X]).natDegree + n ≤ n + 1 := by rw [natDegree_X]; omega
  rw [cover_derivative, resultant_C_mul_right, cover_decomposition,
      resultant_add_mul_left _ _ _ _ _ hx hg, resultant_C_mul_left]
  rw [Nat.add_comm n 1, resultant_add_left_deg _ _ _ _ _ (natDegree_X_sub_C_le x),
      resultant_X_sub_C_left _ _ _ hg, hg1, one_pow, mul_one,
      eval_add, eval_pow, eval_X, eval_C]
  ring

/-- Monic discriminant, including the sign. This works over any field. -/
theorem cover_discr {n : ℕ} (hn : 0 < n) (w x : F) :
    (cover n w x).discr =
      (-1) ^ ((n + 1) * n / 2 + n * n) *
        ((n : F) + 1) ^ (n + 1) * (n * w) ^ n * (x ^ n + w) := by
  obtain ⟨hd, hm⟩ := cover_degree hn w x
  have hpos : 0 < (cover n w x).degree := by
    rw [← natDegree_pos_iff_degree_pos, hd]
    omega
  have h := resultant_deriv hpos
  rw [hd, hm.leadingCoeff, mul_one, Nat.add_sub_cancel, cover_resultant hn] at h
  have hs : (-1 : F) ^ ((n + 1) * n / 2) * (-1) ^ ((n + 1) * n / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [pow_add]
  calc
    _ = (-1 : F) ^ ((n + 1) * n / 2) *
        ((-1) ^ ((n + 1) * n / 2) * (cover n w x).discr) := by rw [← mul_assoc, hs, one_mul]
    _ = _ := by rw [← h]; ring

/-- When A*x is invertible, all of the varying part of the discriminant
is a single factor 1 + A*x^(n+1). -/
theorem scaled_discr {n : ℕ} (hn : 0 < n) {A x : F} (h : A * x ≠ 0) :
    (A * x) ^ (n + 1) * (cover n (A * x)⁻¹ x).discr =
      (-1) ^ ((n + 1) * n / 2 + n * n) *
        ((n : F) + 1) ^ (n + 1) * (n : F) ^ n * (1 + A * x ^ (n + 1)) := by
  rw [cover_discr hn, mul_pow (n : F), inv_pow]
  have hA := left_ne_zero_of_mul h
  have hx := right_ne_zero_of_mul h
  have ht : (A * x) ^ n ≠ 0 := pow_ne_zero _ h
  rw [pow_succ (A * x), pow_succ x]
  field_simp
  ring

/-- The good-prime repeated-root test, stated over the residue field or
any extension. The derivative of the derivative at a repeated root is
nonzero, so the possible multiple root is exactly double. -/
theorem repeated_root {n : ℕ} (hn : (n : F) ≠ 0) (hd : (n : F) + 1 ≠ 0)
    {w x : F} (hw : w ≠ 0) (hx : x ≠ 0) (t : F) :
    (eval t (cover n w x) = 0 ∧ eval t (derivative (cover n w x)) = 0) ↔
      (t = x ∧ x ^ n + w = 0 ∧
        eval t (derivative (derivative (cover n w x))) ≠ 0) := by
  rw [cover_derivative, cover_decomposition]
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_pow]
  constructor
  · rintro ⟨h0, h1⟩
    have hg := (mul_eq_zero.mp h1).resolve_left hd
    rw [hg, zero_mul, add_zero] at h0
    have ht := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hn hw))
    subst t
    refine ⟨rfl, hg, ?_⟩
    rw [derivative_C_mul, derivative_add, derivative_X_pow, derivative_C, add_zero,
      eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero hd (mul_ne_zero hn (pow_ne_zero _ hx))
  · rintro ⟨rfl, h0, _⟩
    simp [h0]

theorem repeated_root_scaled {n : ℕ} (hn : (n : F) ≠ 0) (hd : (n : F) + 1 ≠ 0)
    {A x : F} (h : A * x ≠ 0) (t : F) :
    (eval t (cover n (A*x)⁻¹ x) = 0 ∧
      eval t (derivative (cover n (A*x)⁻¹ x)) = 0) ↔
      t = x ∧ 1 + A * x ^ (n + 1) = 0 := by
  have hx := right_ne_zero_of_mul h
  have he : x ^ n + (A*x)⁻¹ = 0 ↔ 1 + A * x ^ (n+1) = 0 := by
    rw [← mul_eq_zero_iff_left h, mul_add, mul_inv_cancel₀ h, pow_succ]
    ring_nf
  rw [repeated_root hn hd (inv_ne_zero h) hx, he]
  constructor
  · exact fun h0 => ⟨h0.1, h0.2.1⟩
  · rintro ⟨rfl, h0⟩
    refine ⟨rfl, h0, ?_⟩
    rw [cover_derivative, derivative_C_mul, derivative_add, derivative_X_pow, derivative_C,
      add_zero, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero hd (mul_ne_zero hn (pow_ne_zero _ hx))

end
end TrinomialCover
