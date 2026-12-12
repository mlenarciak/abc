import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Numerical transfers for the adaptive rounding proof include a signed Taylor
bound, the extra coordinate recording a weighted signed error, and
a reciprocal-scale counting lemma.
-/

namespace AdaptiveRounding

open Finset

/-- At each prime the Taylor loss depends only on one side of the
approximation error. Everything is cleared of denominators. -/
theorem signed_taylor (q e a D j n : ℕ) (h : D ≤ q*j+n) :
    D * min (q*a) e ≤ q*(e*j+a*n) := by
  calc
    _ ≤ (q*j+n) * min (q*a) e := Nat.mul_le_mul_right _ h
    _ = q*j*min (q*a) e + n*min (q*a) e := by ring
    _ ≤ q*j*e + n*(q*a) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _))
        (Nat.mul_le_mul_left _ (min_le_left _ _))
    _ = _ := by ring

/-- A difference of indices which match in the additional weighted
coordinate has a small weighted error even if the absolute errors
in individual coordinates were allowed to be larger. -/
theorem signed_match {ι : Type*} (I : Finset ι) (s t u v : ι → ℝ)
    (x y tol : ℝ)
    (h : |(∑ i ∈ I, t i * (x * s i - u i)) -
          (∑ i ∈ I, t i * (y * s i - v i))| ≤ tol) :
    |∑ i ∈ I, t i * ((x-y) * s i - (u i-v i))| ≤ tol := by
  rw [← sum_sub_distrib] at h
  convert h using 3
  ring

/-- If active at a reciprocal scale x=1/ν then d*x ≤ the atom's
weight. The atom contributes at most that weight over any finite
increasing mesh of reciprocal scales. -/
theorem mesh_atom (d t : ℝ) (x F : ℕ → ℝ) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hx : 0 ≤ x 0)
    (h : ∀ i, F i ≤ d * (x (i+1)-x i))
    (ha : ∀ i, 0 < F i → d * x (i+1) ≤ t) (k : ℕ) :
    (∑ i ∈ range k, F i) ≤ t := by
  have hh : ∀ n : ℕ, (∑ i ∈ range n, F i) ≤ d * x n := by
    intro n
    induction n with
    | zero => simpa using mul_nonneg hd hx
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [h n, ih]
  induction k with
  | zero => simpa
  | succ k ih =>
    by_cases h0 : 0 < F k
    · exact (hh (k+1)).trans (ha k h0)
    · rw [sum_range_succ]
      linarith only [ih,h0]

theorem mesh_total {ι : Type*} (I : Finset ι) (d : ℝ)
    (x : ℕ → ℝ) (t : ι → ℝ) (F : ℕ → ι → ℝ) (hd : 0 ≤ d)
    (ht : ∀ a ∈ I, 0 ≤ t a) (hx : 0 ≤ x 0)
    (h : ∀ a ∈ I, ∀ i, F i a ≤ d * (x (i+1)-x i))
    (ha : ∀ a ∈ I, ∀ i, 0 < F i a → d * x (i+1) ≤ t a) (k : ℕ) :
    (∑ i ∈ range k, ∑ a ∈ I, F i a) ≤ ∑ a ∈ I, t a := by
  rw [sum_comm]
  exact sum_le_sum (fun a hA => mesh_atom d (t a) x (fun i => F i a)
    hd (ht a hA) hx (h a hA) (ha a hA) k)

end AdaptiveRounding
