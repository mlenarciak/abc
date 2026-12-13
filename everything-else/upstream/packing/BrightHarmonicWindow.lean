import BrightHarmonicBasis

/-!
# A finite positive Jacobi window

The coefficients (j+1)(L-j) have a constant negative second
difference and zero boundary values. A fixed sufficiently large
window works, independently of the dimension.
-/

noncomputable section
open Real MeasureTheory Filter Topology
open BrightABC.Sphere

namespace BrightABC.Harmonic

open Polynomial

def q (L i : ℕ) : ℝ := i * ((L : ℝ) + 1 - i)
def weight (b : ℝ) (L i : ℕ) : ℝ := q L i / b ^ i

lemma q_floor {L j : ℕ} (hj : j < L) : (L : ℝ) ≤ q L (j+1) := by
  have hh : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  unfold q
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

lemma q_diff (L j : ℕ) :
    q L j + q L (j+2) = 2 * q L (j+1) - 2 := by
  unfold q
  push_cast
  ring

lemma weight_zero (b : ℝ) (L : ℕ) : weight b L 0 = 0 := by simp [weight, q]

lemma weight_end (b : ℝ) (L : ℕ) : weight b L (L+1) = 0 := by simp [weight, q]

lemma weight_pos {b : ℝ} (hb : 0 < b) {L j : ℕ} (hj : j < L) :
    0 < weight b L (j+1) := by
  have hL : 0 < (L : ℝ) := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  exact div_pos (hL.trans_le (q_floor hj)) (by positivity)

lemma weight_nonneg {b : ℝ} (hb : 0 < b) {L j : ℕ} (hj : j ≤ L+1) :
    0 ≤ weight b L j := by
  have ht : (j : ℝ) ≤ L + 1 := by exact_mod_cast hj
  exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr ht)) (by positivity)

lemma window_coeff {b r B : ℝ} {L j : ℕ} (hb : 0 < b)
    (hL : 2 * b ≤ (2 * b - r) * L) (hr : r < 2 * b)
    (hj : j < L) (hB : b ^ 2 ≤ B) :
    0 ≤ weight b L j + B * weight b L (j+2) - r * weight b L (j+1) := by
  rw [sub_nonneg]
  have h₀ : 0 ≤ weight b L (j+2) := weight_nonneg hb (by omega)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right hB h₀) _)
  have he : weight b L j + b ^ 2 * weight b L (j+2) =
      b * (q L j + q L (j+2)) / b ^ (j+1) := by
    unfold weight
    rw [pow_add, pow_succ]
    field_simp
    ring
  rw [he, q_diff, weight, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_left (q_floor hj) (sub_nonneg.mpr hr.le)]

def window (n k L : ℕ) (b : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range L, C (weight b L (j+1)) * basis n (k+j+1)

lemma window_eval (n k L : ℕ) (b t : ℝ) :
    (window n k L b).eval t =
      ∑ j ∈ Finset.range L, weight b L (j+1) * (basis n (k+j+1)).eval t := by
  simp [window, eval_finsetSum]

lemma window_degree (n k L : ℕ) (b : ℝ) :
    (window n k L b).natDegree ≤ k + L := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hh := Finset.mem_range.mp hj
  exact Polynomial.natDegree_mul_le.trans (by
    rw [natDegree_C]
    have := basis_degree n (k+j+1)
    omega)

lemma window_positive {n L : ℕ} (hn : 3 ≤ n) (k : ℕ) (hL : 0 < L)
    {b : ℝ} (hb : 0 < b) : 0 < (window n k L b).eval 1 := by
  rw [window_eval]
  exact Finset.sum_pos (fun j hj => mul_pos (weight_pos hb (Finset.mem_range.mp hj))
    (basis_positive hn _)) ⟨0, Finset.mem_range.mpr hL⟩

lemma shift (f : ℕ → ℝ) (L : ℕ) :
    (∑ j ∈ Finset.range L, f (j+1)) + f 0 =
      (∑ j ∈ Finset.range L, f j) + f L := by
  rw [← Finset.sum_range_succ', ← Finset.sum_range_succ]

lemma window_mul (n k L : ℕ) (b r t : ℝ) :
    (t - r) * (window n k L b).eval t =
      beta n (k+1) * weight b L 1 * (basis n k).eval t +
      weight b L L * (basis n (k+L+1)).eval t +
        ∑ j ∈ Finset.range L,
          (weight b L j + beta n (k+j+2) * weight b L (j+2) - r * weight b L (j+1)) *
          (basis n (k+j+1)).eval t := by
  have hi := shift (fun i => weight b L i * (basis n (k+i+1)).eval t) L
  have lo := shift (fun i => beta n (k+i+1) * weight b L (i+1) *
    (basis n (k+i)).eval t) L
  simp only [weight_zero, zero_mul, add_zero, ← Nat.add_assoc] at hi
  simp only [weight_end, mul_zero, zero_mul, add_zero, ← Nat.add_assoc] at lo
  have he (j : ℕ) :
      (t-r) * (weight b L (j+1) * (basis n (k+j+1)).eval t) =
        weight b L (j+1) * (basis n (k+j+2)).eval t +
        beta n (k+j+1) * weight b L (j+1) * (basis n (k+j)).eval t -
        r * weight b L (j+1) * (basis n (k+j+1)).eval t := by
    linear_combination weight b L (j+1) * basis_rec n (k+j) t
  rw [window_eval, Finset.mul_sum]
  simp_rw [he, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

variable {I W : Type} [Fintype W] [Fintype I]

omit [Fintype W] in
lemma pos_sum (s : Finset ℕ) (f : ℕ → W → W → ℝ)
    (h : ∀ i ∈ s, Pos (f i)) : Pos (fun x y => ∑ i ∈ s, f i x y) := by
  unfold Pos
  have hh : (∑ i ∈ s, Matrix.of (f i)).PosSemidef :=
    Matrix.posSemidef_sum _ h
  convert hh using 1
  ext x y
  simp [Matrix.sum_apply]

theorem window_psd {n L k : ℕ} (hn : 3 ≤ n) (hI : Fintype.card I = n)
    (u : W → I → ℝ) (hu : ∀ x, dot (u x) (u x) = 1)
    {r b : ℝ} (hb : 0 < b) (hr : r < 2 * b)
    (hL : 2 * b ≤ (2 * b - r) * L)
    (hβ : ∀ j < L, b ^ 2 ≤ beta n (k+j+2)) :
    Pos (fun x y => (window n k L b).eval (dot (u x) (u y))) ∧
    Pos (fun x y => (dot (u x) (u y) - r) *
      (window n k L b).eval (dot (u x) (u y))) := by
  have h := basis_psd hn hI u hu
  constructor
  · simp_rw [window_eval]
    exact pos_sum _ (fun j x y => weight b L (j+1) * (basis n (k+j+1)).eval (dot (u x) (u y)))
      (fun j hj => (h _).scale (weight_pos hb (Finset.mem_range.mp hj)).le)
  simp_rw [window_mul]
  have h₁ := (h k).scale (mul_nonneg (beta_pos hn (by omega : 1 ≤ k+1)).le
    (weight_nonneg hb (by omega : 1 ≤ L+1)))
  have h₂ := (h (k+L+1)).scale (weight_nonneg hb (by omega : L ≤ L+1))
  refine (h₁.add h₂).add ?_
  exact pos_sum _ (fun j x y =>
    (weight b L j + beta n (k+j+2) * weight b L (j+2) - r * weight b L (j+1)) *
      (basis n (k+j+1)).eval (dot (u x) (u y))) fun j hj =>
        (h _).scale (window_coeff hb hL hr (Finset.mem_range.mp hj)
          (hβ j (Finset.mem_range.mp hj)))

end BrightABC.Harmonic
