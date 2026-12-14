import ABCHeight.Descent.Amplitude

/-!
# Consecutive tangent directions at a zero node

For the consecutive powers k+i, the original and derivative directions
can be divided by z^k after subtracting their common leading part.
The resulting invariance is an identity of ordinary polynomials in z.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial
open LaurentPolynomial (T)

variable {K R σ : Type*} [CommRing K] [CommRing R]

lemma increment_unit {z t : R} (ht : z*t = 1) (a b : R) (n : ℕ) :
    increment z a b n = (a + b*(n : R)*t)*z^n := by
  cases n with
  | zero => simp [increment]
  | succ n =>
    rw [increment, Nat.succ_sub_one, pow_succ]
    have h : b*((n+1 : ℕ) : R)*t*(z^n*z) = b*((n+1 : ℕ) : R)*z^n := by
      calc
        _ = b*((n+1 : ℕ) : R)*z^n*(z*t) := by ring
        _ = _ := by rw [ht, mul_one]
    rw [add_mul, h]

lemma increment_normalized {z t : R} (ht : z*t = 1) (a b : R) (k i : ℕ) :
    increment z ((a-b*k*t)*t^k) (b*t^k) (k+i) = increment z a b i := by
  rw [increment_unit ht, increment_unit ht, Nat.cast_add, pow_add]
  calc
    _ = (a + b*i*t) * z^i * (z*t)^k := by rw [mul_pow]; ring
    _ = _ := by simp [ht]

/-- At every node, including zero, consecutive powers starting at k
give invariance of the peak under the regularized increments for
powers starting at zero. -/
theorem peak_regular (k : ℕ) (P : MP ℕ K) (f : K →+* R[X])
    (a b : R[X]) (x : ℕ → R[X]) :
    specialize f X (fun i => x i + increment X a b i) (peak (k+·) P) =
      specialize f X x (peak (k+·) P) := by
  apply toLaurent_injective
  rw [carry, carry]
  let z : LaurentPolynomial R := toLaurent X
  let t : LaurentPolynomial R := T (-1)
  have ht : z*t = 1 := by
    unfold z t
    rw [toLaurent_X, ← LaurentPolynomial.T_add, show (1 : ℤ) + -1 = 0 by decide,
      LaurentPolynomial.T_zero]
  have h := peak_invariant (k+·) P (toLaurent.comp f) z
    ((toLaurent a-toLaurent b*k*t)*t^k) (toLaurent b*t^k) (fun i => toLaurent (x i))
  simp_rw [increment_normalized ht] at h
  simp only [map_add, increment, map_mul, map_pow, map_natCast] at h ⊢
  exact h

lemma eval_increment_zero (a b : R[X]) (j : ℕ) :
    eval 0 (increment X a b j) =
       if j = 0 then eval 0 a else if j = 1 then eval 0 b else 0 := by
  match j with
  | 0 => simp [increment]
  | 1 => simp [increment]
  | n+2 =>
    simp [increment, pow_succ]

end ABCHeight.Descent.Tangent
