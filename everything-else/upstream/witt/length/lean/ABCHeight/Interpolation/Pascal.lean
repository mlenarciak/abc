import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Width of a univariate jet

The Hasse coefficient at one is a binomial moment of the coefficients.
Translating the whole exponent list one step preserves its first nonzero
moment by Pascal's identity, including in positive characteristic.
-/

namespace ABCHeight.Interpolation

open Finset

variable {ι K : Type*} [CommRing K]

/-- Coefficient of T^j in the indicated sum of powers of 1+T. -/
def moment (s : Finset ι) (c : ι → K) (e : ι → ℕ) (j : ℕ) : K :=
  ∑ x ∈ s, c x * ((e x).choose j : K)

theorem moment_step (s : Finset ι) (c : ι → K) (e : ι → ℕ)
    (he : ∀ x ∈ s, 1 ≤ e x) (j : ℕ) :
    moment s c e (j + 1) =
      moment s c (fun x => e x - 1) j + moment s c (fun x => e x - 1) (j + 1) := by
  unfold moment
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h : e x = (e x - 1).succ := by have := he x hx; omega
  calc
    _ = c x * (((e x - 1).succ).choose (j+1) : K) := by rw [← h]
    _ = _ := by rw [Nat.choose_succ_succ, Nat.cast_add, mul_add]

/-- The order at one cannot exceed the width of the support. -/
theorem moment_width (s : Finset ι) (c : ι → K) (e : ι → ℕ) (b m : ℕ)
    (lo : ∀ x ∈ s, m ≤ e x)
    (first : moment s c e b ≠ 0)
    (prev : ∀ j < b, moment s c e j = 0) :
    ∃ x ∈ s, m + b ≤ e x := by
  induction m generalizing e with
  | zero =>
    obtain ⟨x, hx, hc⟩ := exists_ne_zero_of_sum_ne_zero first
    refine ⟨x, hx, ?_⟩
    rw [zero_add]
    by_contra! h
    exact hc (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero])
  | succ m ih =>
    let f := fun x => e x - 1
    have low (x : ι) (hx : x ∈ s) : m ≤ f x := by
      have := lo x hx
      dsimp [f]
      omega
    have one (x : ι) (hx : x ∈ s) : 1 ≤ e x := by have := lo x hx; omega
    have same : ∀ j ≤ b, moment s c e j = moment s c f j := by
      intro j
      induction j with
      | zero => intro _; simp [moment]
      | succ j ind =>
        intro hj
        have h : moment s c f j = 0 := (ind (by omega)).symm.trans (prev j hj)
        rw [moment_step s c e one j, show moment s c (fun x => e x - 1) j = 0 from h,
          zero_add]
    obtain ⟨x, hx, hb⟩ := ih f low (by rw [← same b le_rfl]; exact first)
      (fun j hj => (same j hj.le).symm.trans (prev j hj))
    refine ⟨x, hx, ?_⟩
    have := one x hx
    dsimp [f] at hb
    omega

end ABCHeight.Interpolation
