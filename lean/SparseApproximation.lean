import Mathlib.Tactic

/-!
Selected finite steps of simultaneous approximation and congruences at
moving moduli. The height inequalities from the Subspace Theorem and the
construction of the sequence field are not formalized here.
-/
namespace SparseApproximation
open Finset

/-- Translation of polynomials in a monomial basis, weighted on input. -/
def shiftMatrix {R : Type*} [CommRing R] (n : ℕ) (C : R) (u : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (Nat.choose j.val i.val : R) * C^(j.val-i.val) * u j

/-- Exact determinant of the square Taylor block in every size. -/
theorem shift_det {R : Type*} [CommRing R] (n : ℕ) (C : R) (u : Fin n → R) :
    (shiftMatrix n C u).det = ∏ j, u j := by
  have ht : (shiftMatrix n C u).BlockTriangular id := by
    intro i j hij
    have hh : j.val < i.val := hij
    simp [shiftMatrix,Nat.choose_eq_zero_of_lt hh]
  rw [Matrix.det_of_upperTriangular ht]
  simp [shiftMatrix]

theorem power_det {R : Type*} [CommRing R] (n : ℕ) (C F : R) (u : Fin n → ℕ) :
    (shiftMatrix n C (fun j => F^(u j))).det = F^(∑ j, u j) := by
  rw [shift_det,Finset.prod_pow_eq_pow_sum]

/-- Integrality of the pole columns. -/
theorem negative_power {R : Type*} [CommMonoid R] (p F : R) (n : ℕ)
    (hp : p^2 ∣ F) : p^n ∣ F^((n+1)/2) := by
  refine dvd_trans ?_ (pow_dvd_pow_of_dvd hp ((n+1)/2))
  rw [← pow_mul]
  exact pow_dvd_pow p (by omega)
/-- The order conditions on Taylor coefficients suffice for divisibility. -/
theorem taylor_mod {R : Type*} [CommRing R] (M y : R) (n : ℕ) (u : ℕ → R)
    (hy : M ∣ y) (hu : ∀ i < n, M^(n-i) ∣ u i) :
    M^n ∣ ∑ i ∈ range (n+1), u i * y^i := by
  apply Finset.dvd_sum
  intro i hi
  have hn : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have he : M^(n-i) ∣ u i := by
    rcases hn.eq_or_lt with h|h
    · simp [h]
    · exact hu i h
  have hh := mul_dvd_mul he (pow_dvd_pow_of_dvd hy i)
  rwa [← pow_add,Nat.sub_add_cancel hn] at hh

/-- The two order tests, at overlapping primes of M and p. -/
theorem clipping (o a b e f : ℤ)
    (h₁ : b-o ≤ e) (h₂ : a-o ≤ f) :
    a+b-o ≤ max e f + min a b := by omega

theorem shift_loss (i j a r c : ℝ) :
    i-a*r+(a+j)*(r-c) = i+j*r-(a+j)*c := by ring

/-- Mixed loss of the d Taylor quotients. -/
theorem triangular_sum (d : ℕ) :
    2 * ∑ i ∈ range d, ((d:ℝ)-i) = (d:ℝ)*(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    push_cast
    have he : ∑ i ∈ range d, ((d:ℝ)+1-i) =
        (∑ i ∈ range d, ((d:ℝ)-i)) + d := by
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      ring
    rw [he]
    linarith
theorem slope (a b s : ℝ) :
    (1-s)*a^2+s*b^2 = s*(1-s)*(a+b)^2+(a-s*(a+b))^2 := by ring

/-- Subtracting the full d-fold denominator from the missing-column
cost leaves exactly the gain d(d+1) / 2. -/
theorem mixed_weight (d M δ H : ℝ)
    (h : 0 ≤ H-d*(d+1)/2*δ + d*(d+1)/2*M - d*(d+1)*M) :
    d*(d+1)/2*(δ+M) ≤ H := by linarith

theorem shift_margin (s : ℝ) (hs : 3/4 ≤ s) :
    max (s/2) (2*(1-s)) + 1/16 ≤ s^2 := by
  rcases le_total (s/2) (2*(1-s)) with h|h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

theorem residual (s μ r : ℝ)
    (h : μ + max 0 (s-r) ≤ s*(1-s)) :
    μ ≤ s*(1-s) ∧ s^2 ≤ r-μ := by
  constructor
  · linarith [le_max_left (0:ℝ) (s-r)]
  · linarith [le_max_right (0:ℝ) (s-r)]

end SparseApproximation
#print axioms SparseApproximation.shift_det
#print axioms SparseApproximation.power_det
#print axioms SparseApproximation.negative_power
#print axioms SparseApproximation.taylor_mod
#print axioms SparseApproximation.clipping
#print axioms SparseApproximation.shift_loss
#print axioms SparseApproximation.triangular_sum
#print axioms SparseApproximation.slope
#print axioms SparseApproximation.mixed_weight
#print axioms SparseApproximation.shift_margin
#print axioms SparseApproximation.residual
