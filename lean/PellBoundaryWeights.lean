import Mathlib.Tactic

/-!
Weight and dimension calculations for the family of monomials used
in the real-root approximation. Analytic elimination and the application
of the Subspace Theorem are separate written steps.
-/

namespace PellBoundary
open Finset

/-- After eliminating D, the monomial Dⁿ alone has degree n² in d. -/
theorem degree_gap {i j n : ℕ} (hn : 2 ≤ n) (hj : j < n)
    (hw : 2*i+(n+1)*j ≤ n*(n+1)) :
    i+n*j < n^2 := by
  nlinarith [Nat.mul_le_mul_right (n-j) hn, Nat.mul_sub n n j, Nat.mul_sub 2 n j]

/-- Distinct degrees for the n² displayed representatives. -/
theorem representatives {n i j r s : ℕ} (hi : i < n) (hr : r < n)
    (h : i+n*j = r+n*s) : i = r ∧ j = s := by
  have hn : 0 < n := by omega
  have hi' := congrArg (· % n) h
  simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr] at hi'
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hn (Nat.add_left_cancel h)⟩

private theorem series (L : ℕ) :
    2*(∑ i ∈ range L, (i : ℤ)) = (L : ℤ)*(L-1) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Sum of weights, with the factor two included to avoid rounding. -/
theorem total_weight (n M : ℕ) :
    2*(∑ i ∈ range n, ∑ j ∈ range n, ∑ l ∈ range M,
      (2*(i : ℤ) + (n+1)*(j : ℤ) + (n-1)*(l : ℤ))) =
      (n : ℤ)^2*M*(n-1)*(M+n+2) := by
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  linear_combination
    ((n : ℤ)*M*((n : ℤ)+3)) * series n +
    ((n : ℤ)^2*(n-1)) * series M

def rho (n : ℚ) : ℚ := (2*n^2-n+1)/(n^3*(n+1))

theorem boundary_saving (n : ℚ) (hn : 2 ≤ n) :
    2/(n+1)-n*rho n = (n-1)/(n^2*(n+1)) := by
  have h : 0 < n := by linarith
  unfold rho
  field_simp
  ring

theorem four : rho 4 = 29/320 ∧ 1/4-rho 4 = 51/320 ∧ 3/40 < rho 4 := by
  norm_num [rho]

/-- A finite M works whenever the limiting gain is positive and M
dominates the indicated intercept. -/
theorem finite_width {n M γ : ℝ} (hn : 2 ≤ n) (hM : 0 < M)
    (h : γ*(n+1)+(n-1)*(n+2) < M*(γ*n^2*(n+1)-(n-1))) :
    let N := n^2*M
    N*(n-1)*(M+n+2)/(2*(n+1)) < γ*N*(N-1)/2 := by
  have hp : 0 < n := by linarith
  dsimp only
  field_simp
  linarith only [h]

theorem layer_saving {L J cost gain : ℝ}
    (h : 2*J*gain < (L+1)*(gain-cost)) :
    (L+1)*cost-(L-2*J+1)*gain < 0 := by
  linarith

end PellBoundary

#print axioms PellBoundary.degree_gap
#print axioms PellBoundary.total_weight
#print axioms PellBoundary.boundary_saving
#print axioms PellBoundary.four
#print axioms PellBoundary.finite_width
