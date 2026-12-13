import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite comparisons for weighted torus jets. The geometric statements
about curves, covers and blowups are not formalized here.
-/
namespace CharacterJetInterpolation

open Finset

/-- All products of t points in a progression of length m have
exponents between 0 and t(m−1). -/
theorem product_exponents (t m : ℕ)
    (r : Fin t → Fin m) : (∑ i, (r i).val) ≤ t*(m-1) := by
  calc
    _ ≤ ∑ _i : Fin t, (m-1) := by
      exact Finset.sum_le_sum (fun i _ => by have h' := (r i).isLt; omega)
    _ = _ := by simp

/-- For a function of degree at most d choose a branch with weighted
vanishing order no larger than d divided by the total branch mass. -/
theorem select_branch {ι : Type*} (s : Finset ι) (μ a : ι → ℝ)
    (d : ℝ) (hp : ∀ i ∈ s, 0 < μ i) (hs : s.Nonempty)
    (ha : ∑ i ∈ s, a i ≤ d) :
    ∃ i ∈ s, a i * (∑ j ∈ s, μ j) ≤ d * μ i := by
  by_contra hn
  have hc : ∀ i ∈ s, d * μ i < a i * (∑ j ∈ s, μ j) := by
    intro i hi
    exact lt_of_not_ge (fun hh => hn ⟨i,hi,hh⟩)
  have he := Finset.sum_lt_sum_of_nonempty hs hc
  rw [← Finset.mul_sum, ← Finset.sum_mul] at he
  exact not_lt_of_ge (mul_le_mul_of_nonneg_right ha (Finset.sum_pos hp hs).le) he

/-- The order b·μ of the pulled back point ideal is affordable from
a pole degree at least 2μ. This is the numerical part of nefness. -/
theorem degree_bound (q b μ d : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hd : 2*μ ≤ d) : 2*q*(b*μ) ≤ b*q*d := by
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hb hq)]

/-- Sum the exponents selected on successive curve factors. -/
theorem weighted_sum {ι : Type*} [Fintype ι] (ρ : ι → ℝ)
    (μ D N : ℝ) (hι : 0 < (Fintype.card ι : ℝ)) (hN : 0 < N)
    (hμ : 0 < μ)
    (hupper : ∀ i, ρ i * μ ≤ N * D)
    (hlower : 2 * (Fintype.card ι : ℝ) * N ≤ ∑ i, ρ i) :
    2*μ ≤ D := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hupper i)
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (mul_pos hι hN)
  linarith only [hh,mul_le_mul_of_nonneg_right hlower hμ.le]

/-- Distinct monomials have distinct leading exponent vectors on the
finite cover, because each weight is positive. -/
theorem leading_exponents {ι : Type*} (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    Function.Injective (fun c : ι → ℕ => fun i => w i * c i) := by
  intro c d h
  exact funext fun i => Nat.eq_of_mul_eq_mul_left (hw i) (congrFun h i)

/-- The leading scalar is a product of powers of units and nonzero. -/
theorem leading_scalar {ι : Type*} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, u i ≠ 0)
    (c : ι → ℕ) : (∏ i, (u i)^(c i)) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hu i))

end CharacterJetInterpolation

#print axioms CharacterJetInterpolation.product_exponents
#print axioms CharacterJetInterpolation.select_branch
#print axioms CharacterJetInterpolation.degree_bound
#print axioms CharacterJetInterpolation.weighted_sum
#print axioms CharacterJetInterpolation.leading_exponents
#print axioms CharacterJetInterpolation.leading_scalar
