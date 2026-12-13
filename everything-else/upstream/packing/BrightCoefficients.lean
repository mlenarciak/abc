import Mathlib

/-!
# Integer certificates for rational polynomial integrals

The objects in this file have no normalization invariant. Each arithmetic
operation comes with a proof of its meaning over the reals. In particular
the polynomial certificates can be checked using kernel reduction of
ordinary integer expressions.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

structure Fr where
  n : ℤ
  d : ℕ
  hd : 0 < d

namespace Fr

def val (x : Fr) : ℝ := x.n / x.d

def zero : Fr := ⟨0, 1, Nat.zero_lt_one⟩

def one : Fr := ⟨1, 1, Nat.zero_lt_one⟩

def add (x y : Fr) : Fr :=
  ⟨x.n * y.d + y.n * x.d, x.d * y.d, Nat.mul_pos x.hd y.hd⟩

def sub (x y : Fr) : Fr :=
  ⟨x.n * y.d - y.n * x.d, x.d * y.d, Nat.mul_pos x.hd y.hd⟩

def mul (x y : Fr) : Fr :=
  ⟨x.n * y.n, x.d * y.d, Nat.mul_pos x.hd y.hd⟩

def pow (x : Fr) (k : ℕ) : Fr :=
  ⟨x.n ^ k, x.d ^ k, Nat.pow_pos x.hd⟩

def le (x y : Fr) : Prop := x.n * y.d ≤ y.n * x.d

instance (x y : Fr) : Decidable (le x y) :=
  inferInstanceAs (Decidable (x.n * y.d ≤ y.n * x.d))

theorem dpos (x : Fr) : 0 < (x.d : ℝ) := by exact_mod_cast x.hd

lemma val_zero : zero.val = 0 := by norm_num [zero, val]

lemma val_one : one.val = 1 := by norm_num [one, val]

lemma val_add (x y : Fr) : (x.add y).val = x.val + y.val := by
  simp only [add, val]
  push_cast
  have := x.dpos
  have := y.dpos
  field_simp

lemma val_sub (x y : Fr) : (x.sub y).val = x.val - y.val := by
  simp only [sub, val]
  push_cast
  have := x.dpos
  have := y.dpos
  field_simp

lemma val_mul (x y : Fr) : (x.mul y).val = x.val * y.val := by
  simp only [mul, val]
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm

lemma val_pow (x : Fr) (i : ℕ) : (x.pow i).val = x.val ^ i := by
  simp [pow, val, div_pow]

lemma val_le {x y : Fr} (h : x.le y) : x.val ≤ y.val := by
  apply (div_le_div_iff₀ x.dpos y.dpos).mpr
  unfold le at h
  exact_mod_cast h

lemma val_pos {x : Fr} (h : 0 < x.n) : 0 < x.val :=
  div_pos (by exact_mod_cast h) x.dpos

end Fr

namespace Coefs

open Polynomial

def eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: xs, t => a + t * eval xs t

def add : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | a :: xs, [] => a :: xs
  | a :: xs, b :: ys => (a + b) :: add xs ys

def scale (a : ℤ) (xs : List ℤ) : List ℤ :=
  xs.map (fun x => a * x)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: xs, ys => add (scale a ys) (0 :: mul xs ys)

def diff : List ℤ → List ℤ
  | [] => []
  | _ :: xs => add xs (0 :: diff xs)

def avg : List ℤ → ℕ → Fr
  | [], _ => Fr.zero
  | a :: xs, k => Fr.add ⟨a, k+1, Nat.succ_pos k⟩ (avg xs (k+1))

def atOne : List ℤ → ℤ
  | [] => 0
  | a :: xs => a + atOne xs

def poly : List ℤ → Polynomial ℝ
  | [] => 0
  | a :: xs => C (a : ℝ) + X * poly xs

lemma eval_add (xs ys : List ℤ) (t : ℝ) :
    eval (add xs ys) t = eval xs t + eval ys t := by
  induction xs generalizing ys with
  | nil => simp [add, eval]
  | cons a xs ih =>
    cases ys with
    | nil => simp [add, eval]
    | cons b ys => simp only [add, eval, ih, Int.cast_add]; ring

lemma eval_scale (a : ℤ) (xs : List ℤ) (t : ℝ) :
    eval (scale a xs) t = a * eval xs t := by
  induction xs with
  | nil => simp [scale, eval]
  | cons b xs ih =>
    change eval (a * b :: scale a xs) t = _
    simp only [eval, ih, Int.cast_mul]
    ring

lemma eval_mul (xs ys : List ℤ) (t : ℝ) :
    eval (mul xs ys) t = eval xs t * eval ys t := by
  induction xs with
  | nil => simp [mul, eval]
  | cons a xs ih =>
    simp only [mul, eval_add, eval_scale, eval, ih, Int.cast_zero]
    ring

lemma eval_one (xs : List ℤ) : eval xs 1 = atOne xs := by
  induction xs with
  | nil => simp [eval, atOne]
  | cons a xs ih => simp [eval, atOne, ih]

lemma deriv (xs : List ℤ) (t : ℝ) :
    HasDerivAt (eval xs) (eval (diff xs) t) t := by
  induction xs with
  | nil => exact hasDerivAt_const _ _
  | cons a xs ih =>
    have h := (hasDerivAt_id' t).fun_mul ih
    simp only [diff, eval_add, eval, Int.cast_zero, zero_add]
    simpa only [one_mul, zero_add] using
      (hasDerivAt_const t (a : ℝ)).fun_add h

lemma continuous (xs : List ℤ) : Continuous (eval xs) :=
  continuous_iff_continuousAt.mpr fun t => (deriv xs t).continuousAt

lemma integral (xs : List ℤ) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k * eval xs t) = (avg xs k).val := by
  induction xs generalizing k with
  | nil => simp [eval, avg, Fr.val_zero]
  | cons a xs ih =>
    have he (t : ℝ) :
        t ^ k * eval (a :: xs) t = (a : ℝ) * t ^ k + t ^ (k+1) * eval xs t := by
      rw [eval, pow_succ]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      integral_pow, ih, avg, Fr.val_add]
    · simp [Fr.val, div_eq_mul_inv]
    · exact (by fun_prop : Continuous (fun t : ℝ => (a : ℝ) * t ^ k)).intervalIntegrable _ _
    exact ((continuous_id'.pow _).mul (continuous xs)).intervalIntegrable _ _

lemma poly_eval (xs : List ℤ) (t : ℝ) : (poly xs).eval t = eval xs t := by
  induction xs with
  | nil => simp [eval, poly]
  | cons a xs ih => simp [eval, poly, ih]

lemma degree (xs : List ℤ) : (poly xs).natDegree ≤ xs.length - 1 := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    cases xs with
    | nil => simp [poly]
    | cons b ys =>
      rw [poly]
      apply (natDegree_add_le _ _).trans
      rw [natDegree_C]
      refine max_le (by omega) (natDegree_mul_le.trans ?_)
      rw [natDegree_X]
      simp only [List.length_cons] at *
      omega

end Coefs

end BrightABC.Quantile
