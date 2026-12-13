module
public import MixedLap
public import MixedPositive

/-! Contract the row commutators with the encoding matrix. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Mixed.Row
open Finset
variable {I J C : Type} [Fintype I] [Fintype C]
local notation "V" => Vec (I × C) ℝ
local notation "W" => (J × C → V)

theorem grad_scoped {r : ℕ} (A : I → J → ℤ) (a : J × C) {v : V}
    (hv : scopedVec r v) : scopedVec r (grad A a v) := by
  intro m hm
  by_contra hn
  apply hm
  rw [grad_apply, Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  have h : v (m + slot (i,a.2)) = 0 := by
    by_contra hh
    exact hn (lower r _ _ (hv _ hh))
  simp [down_apply, h]

theorem grad_adj {r : ℕ} (A : I → J → ℤ) (a : J × C) {v : V}
    (hv : scopedVec r v) (w : V) :
    bracket r (grad A a v) w = bracket r v (rise A r a w) := by
  rw [grad_apply, rise_apply, br_sum, br_sum_left]
  refine sum_congr rfl fun i _ => ?_
  rw [br_scale_left, br_scale, adjoint _ _ _ hv]

theorem grad_corner (A : I → J → ℤ) (r : ℕ) (a b : J × C) (v : V) :
    grad A a (rise A r b v) - rise A r b (grad A a v) =
    ∑ i, (A i a.1 : ℝ) • (A i b.1 : ℝ) • corner r (i,a.2) (i,b.2) v := by
  classical
  rw [grad_apply, rise_apply A r b, rise_apply, grad_apply]
  simp only [map_sum, map_smul, Finset.smul_sum]
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  have step (j : I) :
      (A i a.1 : ℝ) • (A j b.1 : ℝ) • down (i,a.2) (up r (j,b.2) v) -
      (A j b.1 : ℝ) • (A i a.1 : ℝ) • up r (j,b.2) (down (i,a.2) v) =
      (A i a.1 : ℝ) • (A j b.1 : ℝ) • corner r (i,a.2) (j,b.2) v := by
    rw [smul_comm (A j b.1 : ℝ)]
    simp only [corner, LinearMap.sub_apply, LinearMap.comp_apply, smul_sub]
  simp_rw [step]
  rw [sum_eq_single i]
  · intro j _ hj
    rw [corner_zero r (show (i,a.2).1 ≠ (j,b.2).1 from Ne.symm hj)]
    simp
  · simp

theorem swap3 {A B D M : Type} [Fintype A] [Fintype B] [Fintype D]
    [AddCommMonoid M] (f : A → B → D → M) :
    ∑ a, ∑ b, ∑ d, f a b d = ∑ d, ∑ a, ∑ b, f a b d := by
  conv => lhs; arg 2; ext a; rw [sum_comm]
  rw [sum_comm]

variable [Fintype J]

def frame (A : I → J → ℤ) (y : W) (i : I) (h : C) : V :=
  ∑ j, (A i j : ℝ) • y (j,h)

theorem contract (A : I → J → ℤ) (r : ℕ) (y : W) :
    ∑ a, ∑ b, bracket r (y a) (grad A a (rise A r b (y b)) -
      rise A r b (grad A a (y b))) =
    ∑ i, ∑ h, ∑ k, bracket r (frame A y i h)
      (corner r (i,h) (i,k) (frame A y i k)) := by
  simp only [grad_corner, br_sum]
  rw [swap3]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_prod_type]
  conv => lhs; rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [swap3]
  refine sum_congr rfl fun k _ => ?_
  simp only [frame, br_sum_left, map_sum, map_smul, br_sum, br_scale, br_scale_left,
    Finset.mul_sum]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

theorem lap_expand (A : I → J → ℤ) (r : ℕ) (y : W)
    (hy : ∀ a, scopedVec r (y a)) :
    ∑ a, bracket r (y a) (lap A r y a) =
      (∑ i, ∑ h, ∑ k, bracket r (frame A y i h)
        (corner r (i,h) (i,k) (frame A y i k))) +
      ∑ a, ∑ b, bracket r (grad A b (y a)) (grad A b (y a)) := by
  rw [← contract, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [lap_apply, divg_apply, map_sum, br_add, br_sum, br_sum, ← sum_add_distrib,
      ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [map_sub, br_sub, br_sub, grad_adj _ _ (hy _)]
  ring

end ABCHeight.Mixed.Row
