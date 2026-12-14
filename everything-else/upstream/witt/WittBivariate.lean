import WittLayers
import WittArcL
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# A two-variable coefficient comparison

Use an independent perturbation variable `u` first. On the curve
`u = t^s z`, the coefficient of `t^r` is polynomial in `z`. Its degree
is at most `r/s`, with the boundary term visible already at `t = 0`
before the substitution.
-/

noncomputable section

open Finset Polynomial
namespace ABCHeight.WittArc

variable {k : Type*} [Field k]

def along (A : k[X][X]) (s : ℕ) (z : k) : k[X] :=
  A.eval (X^s * C z)

def rowPoly (A : k[X][X]) (s r : ℕ) : k[X] :=
  ∑ b ∈ A.support, C (if s*b ≤ r then (A.coeff b).coeff (r-s*b) else 0) * X^b

theorem row_eval (A : k[X][X]) (s r : ℕ) (z : k) :
    (rowPoly A s r).eval z = (along A s z).coeff r := by
  rw [rowPoly, eval_finsetSum, along, eval_eq_sum, sum_def, finsetSum_coeff]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, ← map_pow,
    ← mul_assoc, coeff_mul_C, coeff_mul_X_pow']

theorem row_coeff (A : k[X][X]) (s r b : ℕ) :
    (rowPoly A s r).coeff b = if s*b ≤ r then (A.coeff b).coeff (r-s*b) else 0 := by
  rw [rowPoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hb : b ∈ A.support
  · rw [sum_eq_single_of_mem b hb]
    · simp
    · exact fun a _ ha => ite_eq_right (Ne.symm ha)
  · have hh : A.coeff b = 0 := by simpa [mem_support_iff] using hb
    rw [hh, coeff_zero, ite_self]
    exact sum_eq_zero fun a ha => ite_eq_right (by rintro rfl; exact hb ha)

theorem row_degree (A : k[X][X]) (s r : ℕ) (hs : 0 < s) :
    (rowPoly A s r).natDegree ≤ r / s := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro b hb
  rw [row_coeff, ite_eq_right]
  exact fun H => hb.not_ge ((Nat.le_div_iff_mul_le hs).mpr (by rwa [mul_comm]))

theorem row_boundary (A : k[X][X]) (s b : ℕ) :
    (rowPoly A s (s*b)).coeff b = (A.map (evalRingHom 0)).coeff b := by
  rw [row_coeff, ite_eq_left (le_refl _), Nat.sub_self, coeff_map]
  exact (coeff_zero_eq_eval_zero _)

variable {p : ℕ} [Fact p.Prime]

def plane (h : ℕ) (P : MP k) (R : WittVector p k) : k[X][X] :=
  let cc : k →+* k[X][X] := C.comp C
  MvPolynomial.eval₂Hom cc (L h (C X) X (WittVector.map cc R)).coeff P

theorem plane_eval (h : ℕ) (P : MP k) (R : WittVector p k) (t u : k) :
    ((plane h P R).map (evalRingHom t)).eval u =
      MvPolynomial.eval (L h t u R).coeff P := by
  let cp := (C : k[X] →+* k[X][X]).comp C
  let φ : k[X][X] →+* k := eval₂RingHom (evalRingHom t) u
  have hc : φ.comp cp = RingHom.id k := by
    ext x
    change eval₂ (evalRingHom t) u (C (C x)) = x
    rw [eval₂_C]
    exact eval_C
  have hx : φ (X : k[X][X]) = u := eval₂_X _ _
  have ht : φ (C X) = t := by
    change eval₂ (evalRingHom t) u (C X) = t
    rw [eval₂_C]
    exact eval_X
  have hw : WittVector.map φ (WittVector.map cp R) = R := by
    ext j
    exact DFunLike.congr_fun hc (R.coeff j)
  rw [← eval₂_eq_eval_map]
  change φ (MvPolynomial.eval₂Hom cp (L h (C X) X (WittVector.map cp R)).coeff P) = _
  rw [MvPolynomial.map_eval₂Hom, hc]
  simp_rw [← WittVector.map_coeff, L_map, ht, hx, hw]
  rfl

theorem along_eval (h : ℕ) (P : MP k) (R : WittVector p k) (s : ℕ) (z t : k) :
    (along (plane h P R) s z).eval t =
      MvPolynomial.eval (L h t (t^s*z) R).coeff P := by
  rw [← plane_eval, along, ← eval₂_eq_eval_map]
  have hev : (evalRingHom t) (X^s * C z) = t^s*z := by
    change eval t _ = _
    rw [eval_mul, eval_C, eval_pow, eval_X]
  rw [← hev, eval₂_at_apply]
  rfl

end ABCHeight.WittArc
