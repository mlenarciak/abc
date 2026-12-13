import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The unit minor in "Prime powers covering two sides of an abc triple".
The finite label set can have any shape. Only the original matrix before
vertical differences requires downward closure of each vertical fiber.
-/

namespace TwoSideMinor

open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem det_by_support (M : Matrix ι ι ℤ)
    (diag : ∀ i, M i i = 1)
    (support : ∀ σ : Equiv.Perm ι, (∀ i, M (σ i) i ≠ 0) → σ = 1) :
    M.det = 1 := by
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [diag]
  · intro σ _ hn
    by_cases hz : ∏ i, M (σ i) i = 0
    · simp [hz]
    · exfalso
      exact hn (support σ (fun i => (Finset.prod_ne_zero_iff.mp hz) i (mem_univ i)))
  · simp

omit [DecidableEq ι] in
private theorem perm_equal (σ : Equiv.Perm ι) (a : ι → ℕ)
    (h : ∀ i, a (σ i) ≤ a i) (i : ι) : a (σ i) = a i :=
  (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun j => a (σ j))
    (g := a) (fun j _ => h j)).mp (Equiv.sum_comp σ a) i (mem_univ i)

def differenced (a : ι → ℕ) (μ : ι → κ → ℕ) (n : (κ → ℕ) → ℕ) :
    Matrix ι ι ℤ := Matrix.of fun i j =>
  if a j ≤ a i then
    ((n (μ j)).choose (a i - a j) : ℤ) * ∏ l, ((μ j l).choose (μ i l) : ℤ)
  else 0

def original (a : ι → ℕ) (μ : ι → κ → ℕ) (n : (κ → ℕ) → ℕ) :
    Matrix ι ι ℤ := Matrix.of fun i j =>
  ((n (μ j) + a j).choose (a i) : ℤ) * ∏ l, ((μ j l).choose (μ i l) : ℤ)

/-- After vertical differences, arbitrary distinct labels suffice. -/
theorem det_differenced (a : ι → ℕ) (μ : ι → κ → ℕ) (n : (κ → ℕ) → ℕ)
    (hinj : Function.Injective (fun i => (a i, μ i))) :
    (differenced a μ n).det = 1 := by
  apply det_by_support
  · intro i
    simp [differenced]
  intro σ h
  have ha (i : ι) : a i ≤ a (σ i) := by
    by_contra hn
    exact h i (by simp [differenced, hn])
  have hm (l : κ) (i : ι) : μ (σ i) l ≤ μ i l := by
    by_contra! hlt
    have hz : (∏ j, ((μ i j).choose (μ (σ i) j) : ℤ)) = 0 :=
      Finset.prod_eq_zero (mem_univ l) (by simp [Nat.choose_eq_zero_of_lt hlt])
    exact h i (by simp [differenced, hz])
  have hsum : ∑ i, a i = ∑ i, a (σ i) := (Equiv.sum_comp σ a).symm
  ext i
  apply hinj
  refine Prod.ext ?_ ?_
  · exact ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := a)
      (g := fun j => a (σ j)) (fun j _ => ha j)).mp hsum i (mem_univ i)).symm
  · funext l
    exact perm_equal σ (fun i => μ i l) (hm l) i

private def vertical (a : ι → ℕ) (μ : ι → κ → ℕ) :
    Matrix ι ι ℤ := Matrix.of fun i j =>
  if μ i = μ j then ((a j).choose (a i) : ℤ) else 0

private theorem det_vertical (a : ι → ℕ) (μ : ι → κ → ℕ)
    (hinj : Function.Injective (fun i => (a i, μ i))) :
    (vertical a μ).det = 1 := by
  apply det_by_support
  · intro i
    simp [vertical]
  intro σ h
  have hm (i : ι) : μ (σ i) = μ i := by
    by_contra hn
    exact h i (by simp [vertical, hn])
  have ha (i : ι) : a (σ i) ≤ a i := by
    by_contra! hlt
    exact h i (by simp [vertical, Nat.choose_eq_zero_of_lt hlt])
  ext i
  exact hinj (Prod.ext (perm_equal σ a ha i) (hm i))

omit [DecidableEq ι] in
private theorem decomposition (a : ι → ℕ) (μ : ι → κ → ℕ) (n : (κ → ℕ) → ℕ)
    (hinj : Function.Injective (fun i => (a i, μ i)))
    (down : ∀ j k, k ≤ a j → ∃ i, a i = k ∧ μ i = μ j) :
    original a μ n = differenced a μ n * vertical a μ := by
  ext i j
  simp only [original, of_apply, Matrix.mul_apply]
  rw [add_comm (n (μ j)), Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  let S := (Finset.range (a i + 1)).filter (fun k => k ≤ a j)
  let T := Finset.univ.filter (fun l => a l ≤ a i ∧ a l ≤ a j ∧ μ l = μ j)
  have left : S ⊆ Finset.range (a i + 1) := Finset.filter_subset _ _
  have right : T ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset left, ← Finset.sum_subset right]
  · symm
    apply Finset.sum_bij (fun l _ => a l)
    · intro l hl
      simp only [T, mem_filter, mem_univ, true_and] at hl
      simp [S, hl.1, hl.2.1]
    · intro l hl l' hl' h
      simp only [T, mem_filter, mem_univ, true_and] at hl hl'
      exact hinj (Prod.ext h (hl.2.2.trans hl'.2.2.symm))
    · intro k hk
      simp only [S, mem_filter, mem_range, Nat.lt_succ_iff] at hk
      obtain ⟨l, h1, h2⟩ := down j k hk.2
      exact ⟨l, by simp [T, h1, h2, hk], h1⟩
    · intro l hl
      simp only [T, mem_filter, mem_univ, true_and] at hl
      simp only [differenced, vertical, of_apply, if_pos hl.1, hl.2.2, if_true]
      ac_rfl
  · intro l _ hl
    by_cases h1 : a l ≤ a i
    · by_cases h2 : a l ≤ a j
      · have hm : μ l ≠ μ j := fun he => hl (by simp [T, h1, h2, he])
        simp [vertical, hm]
      · simp [vertical, Nat.choose_eq_zero_of_lt (lt_of_not_ge h2)]
    · simp [differenced, h1]
  · intro k hk hn
    have hlt : a j < k := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hk, h⟩))
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Every vertical fiber is an initial segment. No regularity is imposed on
its starting offset n, nor on the set of horizontal tuples. -/
theorem det_original (a : ι → ℕ) (μ : ι → κ → ℕ) (n : (κ → ℕ) → ℕ)
    (hinj : Function.Injective (fun i => (a i, μ i)))
    (down : ∀ j k, k ≤ a j → ∃ i, a i = k ∧ μ i = μ j) :
    (original a μ n).det = 1 := by
  rw [decomposition a μ n hinj down, Matrix.det_mul,
      det_differenced a μ n hinj, det_vertical a μ hinj, one_mul]

end TwoSideMinor
