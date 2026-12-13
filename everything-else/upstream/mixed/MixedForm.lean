module
public import MixedAdjoint

/-! Bilinearity of the finite weighted pairing. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Mixed.Row
open Finset
variable {I C B : Type} [Fintype I] [Fintype C]
local notation "V" => Vec (I × C) ℝ

theorem br_comm (r : ℕ) (u v : V) : bracket r u v = bracket r v u := by
  refine sum_congr rfl fun m _ => ?_
  ring

theorem br_nonneg (r : ℕ) (u : V) : 0 ≤ bracket r u u := by
  refine sum_nonneg fun m _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (mass_pos _ _).le (mul_self_nonneg _)

theorem br_add (r : ℕ) (u v w : V) :
    bracket r u (v + w) = bracket r u v + bracket r u w := by
  simp only [bracket, Pi.add_apply, mul_add, sum_add_distrib]

theorem br_sub (r : ℕ) (u v w : V) :
    bracket r u (v - w) = bracket r u v - bracket r u w := by
  simp only [bracket, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem br_scale (r : ℕ) (u v : V) (x : ℝ) :
    bracket r u (x • v) = x * bracket r u v := by
  unfold bracket
  rw [Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem br_scale_left (r : ℕ) (u v : V) (x : ℝ) :
    bracket r (x • u) v = x * bracket r u v := by
  rw [br_comm, br_scale, br_comm]

theorem br_sum (r : ℕ) (u : V) (s : Finset B) (v : B → V) :
    bracket r u (∑ b ∈ s, v b) = ∑ b ∈ s, bracket r u (v b) := by
  simp only [bracket, Finset.sum_apply, Finset.mul_sum]
  rw [sum_comm]

theorem br_sum_left (r : ℕ) (u : V) (s : Finset B) (v : B → V) :
    bracket r (∑ b ∈ s, v b) u = ∑ b ∈ s, bracket r (v b) u := by
  rw [br_comm, br_sum]
  exact sum_congr rfl fun _ _ => br_comm ..

end ABCHeight.Mixed.Row
