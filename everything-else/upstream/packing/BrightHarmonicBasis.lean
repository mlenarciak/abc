import BrightHarmonicRecurrence

/-!
# Monic polynomials on the unit sphere
-/

noncomputable section
open Real MeasureTheory Filter Topology
open BrightABC.Sphere

namespace BrightABC.Harmonic

open Polynomial

def basis (n : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | k + 2 => X * basis n (k+1) - C (beta n (k+1)) * basis n k

lemma basis_rec (n k : ℕ) (t : ℝ) :
    t * (basis n (k+1)).eval t = (basis n (k+2)).eval t +
      beta n (k+1) * (basis n k).eval t := by
  rw [basis, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
  ring

lemma basis_degree (n k : ℕ) : (basis n k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basis]
  | one => simp [basis]
  | more k hk hs =>
    rw [basis]
    apply le_trans (Polynomial.natDegree_sub_le _ _)
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    exact Polynomial.natDegree_mul_le.trans (by rw [natDegree_C]; omega)

def ratio (n k : ℕ) := ((n : ℝ) + k - 2) / width n k

lemma ratio_pos {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : 0 < ratio n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold ratio width
  have hk := Nat.cast_nonneg (α := ℝ) k
  exact div_pos (by linarith) (by linarith)

lemma basis_ratio {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (basis n (k+1)).eval 1 = ratio n k * (basis n k).eval 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  induction k with
  | zero =>
    simp [basis, ratio, width, show (n : ℝ) - 2 ≠ 0 by linarith]
  | succ k ih =>
    have he : beta n (k+1) = (1 - ratio n (k+1)) * ratio n k := by
      unfold beta ratio
      rw [width_succ, add_sub_cancel_right]
      have h : 0 < width n k := by unfold width; linarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast
      field_simp
      unfold width
      ring
    have hh := basis_rec n k 1
    rw [one_mul, he] at hh
    rw [ih] at hh ⊢
    linarith

lemma basis_positive {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : 0 < (basis n k).eval 1 := by
  induction k with
  | zero => simp [basis]
  | succ k h =>
    rw [basis_ratio hn k]
    exact mul_pos (ratio_pos hn k) h

variable {I W : Type} [Fintype I] [Fintype W]

lemma unit_eval (x y : I → ℝ) (hx : dot x x = 1) (hy : dot y y = 1) (k : ℕ) :
    zonal I k x y = (basis (Fintype.card I) k).eval (dot x y) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [zonal, basis]
  | one => simp [zonal, basis]
  | more k hk hs =>
    rw [zonal, basis]
    simp only [step, hx, hy, hk, hs, eval_sub, eval_mul, eval_X, eval_C, one_mul]

theorem basis_psd {n : ℕ} (hn : 3 ≤ n) (hI : Fintype.card I = n)
    (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1) (k : ℕ) :
    Pos (fun x y => (basis n k).eval (dot (u x) (u y))) := by
  subst n
  exact ((zonal_gram hn k).psd u).congr fun x y => unit_eval _ _ (hu x) (hu y) k

end BrightABC.Harmonic
