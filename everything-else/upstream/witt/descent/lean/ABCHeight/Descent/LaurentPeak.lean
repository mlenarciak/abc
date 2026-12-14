import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring

/-!
# Comparing top coefficients by Laurent substitution

A polynomial of degree at most m can be evaluated at L(t)/t, multiplied
by t^m, and specialized at zero.  The surviving value is its m-th
coefficient specialized at zero times L(0)^m.  Everything here works
over arbitrary commutative rings.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial Finset
open LaurentPolynomial (T)

variable {S R : Type*} [CommRing S] [CommRing R]

def clear (P : Polynomial S) (m : ℕ) (g : S →+* R[X]) (L : R[X]) : R[X] :=
  ∑ j ∈ range (m+1), g (P.coeff j) * L ^ j * X ^ (m-j)

lemma clear_zero (P : Polynomial S) (m : ℕ) (g : S →+* R[X]) (L : R[X]) :
    eval 0 (clear P m g L) = eval 0 (g (P.coeff m)) * (eval 0 L)^m := by
  unfold clear
  rw [eval_finsetSum, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self m))]
  · simp
  intro j hj ne
  have hn : m-j ≠ 0 := by have := mem_range.mp hj; omega
  simp [zero_pow hn]

lemma clear_embed (P : Polynomial S) (m : ℕ) (g : S →+* R[X]) (L : R[X])
    (hm : P.natDegree ≤ m) :
    toLaurent (clear P m g L) =
      T (m : ℤ) * eval₂RingHom (toLaurent.comp g) (toLaurent L * T (-1)) P := by
  change _ = _ * eval₂ _ _ _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hm), mul_sum, clear, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hle : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, toLaurent_X_pow, RingHom.comp_apply, mul_pow,
      LaurentPolynomial.T_pow, Int.ofNat_sub hle, mul_neg_one, LaurentPolynomial.T_sub]
  ring

/-- After a varying substitution in the coefficient ring, the leading
coefficient is unchanged if two Laurent evaluations agree and both
numerators of the amplitude have constant term one. -/
theorem top_eq (P : Polynomial S) {m : ℕ} (hm : P.natDegree ≤ m)
    (g g' : S →+* R[X]) (L L' : R[X])
    (hl : eval 0 L = 1) (hl' : eval 0 L' = 1)
    (he : eval₂RingHom (toLaurent.comp g) (toLaurent L * T (-1)) P =
          eval₂RingHom (toLaurent.comp g') (toLaurent L' * T (-1)) P) :
    eval 0 (g (P.coeff m)) = eval 0 (g' (P.coeff m)) := by
  have hc : clear P m g L = clear P m g' L' := by
    apply toLaurent_injective
    rw [clear_embed _ _ _ _ hm, clear_embed _ _ _ _ hm, he]
  simpa only [clear_zero, hl, hl', one_pow, mul_one] using congrArg (eval 0) hc

/-- Value of the constant increment left by (1+a t)(z+b t)^n/t. -/
def increment (z a b : R) (n : ℕ) : R :=
  a*z^n + b*(n : R)*z^(n-1)

lemma exists_increment (z a b : R) (n : ℕ) :
    ∃ Q : R[X], (1 + C a * X) * (C z + C b * X)^n =
      C (z^n) + X*Q ∧ eval 0 Q = increment z a b n := by
  induction n with
  | zero =>
    exact ⟨C a,by rw [pow_zero,mul_one,pow_zero,map_one,mul_comm X],by simp [increment]⟩
  | succ n ih =>
    obtain ⟨Q,hq,h0⟩ := ih
    refine ⟨C b * C (z^n) + Q * (C z + C b * X),?_,?_⟩
    · rw [pow_succ, ← mul_assoc, hq, pow_succ, map_mul]
      ring
    simp only [eval_add, eval_mul, eval_C, h0, eval_X, mul_zero, add_zero, increment,
      Nat.cast_succ, Nat.succ_sub_one]
    cases n with
    | zero => simp [add_comm]
    | succ n =>
      rw [Nat.succ_sub_one]
      simp only [pow_succ, Nat.cast_succ]
      ring

end ABCHeight.Descent.Tangent
