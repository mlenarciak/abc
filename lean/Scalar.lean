import Mathlib.Tactic

namespace ScalarBudget

/-- The factor 2 in the clearing cost cancels scaling a squared Gram norm. -/
theorem cancel (g m : ℝ) (hg : 0 < g) (hm : 0 < m) :
    Real.log (g / m ^ 2) + 2 * Real.log m = Real.log g := by
  rw [Real.log_div hg.ne' (pow_ne_zero _ hm.ne'), Real.log_pow]
  ring

/-- In rank one with no completing vectors this is the exact numerical
content of covolume_add_index_nonneg, with the primitive Gram value retained. -/
theorem line_budget_iff (g m δ volume : ℝ) (hg : 0 < g) (hm : 0 < m) :
    0 ≤ Real.log (g / m^2) + 2*δ + volume ↔
      2*Real.log m ≤ Real.log g + 2*δ + volume := by
  constructor <;> intro H <;> linarith only [H, cancel g m hg hm]

/-- The least local clearing allowance is max(0,e−a₀), with a₀ the least
allowed scalar valuation. At a selected scalar attaining a₀ this is sharp. -/
theorem scalar_optimum (e a₀ : ℤ) :
    max 0 (e-a₀) + a₀ = max e a₀ := by omega

theorem scalar_selection {e a₀ a δ : ℤ}
    (clears : e-a₀ ≤ δ) (nonneg : 0 ≤ δ) (selected : a₀ ≤ a) :
    max e a₀ ≤ δ + a := by omega

/-- A fractional saving in clearing the line gives an upper bound only after
the Gram and volume costs have also been bounded. -/
theorem saving {g m δ h η A : ℝ} (hg : 0 < g) (hm : 0 < m)
    (budget : 0 ≤ Real.log (g / m ^ 2) + 2 * δ + h)
    (disc : δ ≤ (1 - η) * Real.log m + A) :
    2 * η * Real.log m ≤ Real.log g + h + 2 * A := by
  linarith [cancel g m hg hm]

/-- A self-adjoint idempotent on a rational two-dimensional Euclidean space.
Its first column has reduced denominator n²+1. -/
def project (n : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  ((x.1 + n*x.2)/(1+n^2), n*(x.1+n*x.2)/(1+n^2))

theorem project_twice (n : ℚ) (x : ℚ × ℚ) : project n (project n x) = project n x := by
  have hn : (1+n^2 : ℚ) ≠ 0 := by positivity
  ext <;> simp [project] <;> field_simp

theorem project_symmetric (n : ℚ) (x y : ℚ × ℚ) :
    (project n x).1 * y.1 + (project n x).2 * y.2 =
      x.1 * (project n y).1 + x.2 * (project n y).2 := by
  unfold project
  ring

theorem first_entry (n : ℚ) : (project n (1,0)).1 = 1/(1+n^2) := by
  simp [project]

/-- In the actual two-coordinate model the determinant is unchanged, with the
inverse scale on the completing vector. -/
def balance (m : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![m,0;0,1/m]

theorem balance_det {m : ℚ} (hm : m ≠ 0) : (balance m).det = 1 := by
  simp [balance, Matrix.det_fin_two, hm]

theorem balance_vectors {m : ℚ} (hm : m ≠ 0) :
    (balance m).mulVec ![1/m,0] = ![1,0] ∧
      (balance m).mulVec ![0,1] = ![0,1/m] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [balance, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm]

/-- A subspace missing one coordinate can satisfy the numerical spanning bound. -/
theorem missing_one_allowed {b d : ℝ} (hb : b ≠ 0) (hd : b^2 ≤ 4*d) :
    (1-4/b^2)*d ≤ d-1 := by
  have pos : 0 < b^2 := sq_pos_of_ne_zero hb
  have paid : 1 ≤ (4*d)/b^2 := (le_div_iff₀ pos).mpr (by linarith only [hd])
  calc
    (1-4/b^2)*d = d-(4*d)/b^2 := by ring
    _ ≤ _ := by linarith only [paid]

/-- Local expense plus the signed determinant-ratio contribution. -/
theorem local_budget (e a δ : ℝ) (h : e - a ≤ δ) : 2*e ≤ 2*δ + 2*a := by
  linarith

/-- Two opposed local contributions can cancel in the global volume term. -/
theorem transfer (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    2 * Real.log q + 2 * Real.log (p/q) = 2 * Real.log p := by
  rw [Real.log_div hp.ne' hq.ne']
  ring

/-- Finite-support scalar profiles. Weights can be log(p); a is signed. -/
theorem profile {ι : Type*} (primes : Finset ι) (wt e a δ : ι → ℝ)
    (weights : ∀ i ∈ primes, 0 ≤ wt i)
    (clears : ∀ i ∈ primes, e i - a i ≤ δ i) :
    2 * (∑ i ∈ primes, e i * wt i) ≤
      2 * (∑ i ∈ primes, δ i * wt i) + 2 * (∑ i ∈ primes, a i * wt i) := by
  have h := Finset.sum_le_sum (s := primes) (fun i hi =>
    mul_le_mul_of_nonneg_right (show e i ≤ δ i + a i by linarith [clears i hi]) (weights i hi))
  simp only [add_mul, Finset.sum_add_distrib] at h
  linarith

end ScalarBudget

#print axioms ScalarBudget.cancel
#print axioms ScalarBudget.line_budget_iff
#print axioms ScalarBudget.scalar_optimum
#print axioms ScalarBudget.scalar_selection
#print axioms ScalarBudget.saving
#print axioms ScalarBudget.project_twice
#print axioms ScalarBudget.project_symmetric
#print axioms ScalarBudget.first_entry
#print axioms ScalarBudget.balance_det
#print axioms ScalarBudget.balance_vectors
#print axioms ScalarBudget.missing_one_allowed

#print axioms ScalarBudget.local_budget
#print axioms ScalarBudget.transfer

#print axioms ScalarBudget.profile
