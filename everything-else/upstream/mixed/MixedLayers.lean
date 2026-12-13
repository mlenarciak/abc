module
public import MixedFinite

/-! On a pure layer, gradients and divergences stay in the required down-set. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed.Row
open Finset MvPolynomial
variable {I J C K : Type} [Fintype I] [Field K]
local notation "V" => Vec (I × C) K
local notation "W" => (J × C → V)

def forms (A : I → J → ℤ) (a : J × C) : Poly (I × C) K :=
  ∑ i, (A i a.1 : K) • X (i,a.2)

theorem grad_act (A : I → J → ℤ) (a : J × C) (v : V) :
    act (forms A a) v = grad A a v := by
  funext m
  rw [grad_apply, Finset.sum_apply]
  unfold forms act
  rw [Finset.mul_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, MvPolynomial.X, monomial_mul_monomial, one_mul, extend_monomial,
      one_smul]
  rfl

theorem forms_hom (K : Type) [Field K] (A : I → J → ℤ) (a : J × C) :
    IsWeightedHomogeneous (fun _ : I × C => (1:ℕ)) (forms A a : Poly _ K) 1 := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [← MvPolynomial.C_mul']
  exact (isWeightedHomogeneous_X K (fun _ => (1:ℕ)) (i,a.2)).C_mul _

variable [Fintype C] {r d : ℕ}

omit [Fintype I] in
theorem up_layer (x : I × C) {v : V}
    (hv : Layer (safe r) (fun _ => 1) 1 d v) :
    Layer (safe r) (fun _ => 1) 0 d (up r x v) := by
  intro m hm
  obtain ⟨n,hn⟩ := exists_add_of_le (of_up_ne hm)
  rw [add_comm] at hn
  subst m
  rw [up_shift] at hm
  have hn : v n ≠ 0 := by intro hz; rw [hz,mul_zero] at hm; exact hm rfl
  obtain ⟨h1,h2⟩ := hv _ hn
  have he : occ n x.1 ≠ r := by
    intro he
    rw [he, sub_self, mul_zero, zero_mul] at hm
    exact hm rfl
  rw [safe_add, map_add, show wt (fun _ => (1:ℕ)) (slot x) = 1 by simp [slot], add_zero]
  exact ⟨⟨h1, lt_of_le_of_ne (h1 _) he⟩, h2⟩

omit [Fintype I] in
theorem layer_sum {T : Type} [Fintype T] {v : T → V}
    (h : ∀ t, Layer (safe r) (fun _ => 1) 0 d (v t)) :
    Layer (safe r) (fun _ => 1) 0 d (∑ t, v t) := by
  intro m hm
  by_contra hn
  apply hm
  rw [Finset.sum_apply]
  exact sum_eq_zero fun t _ => not_ne_iff.mp (mt (h t m) hn)

variable [Fintype J]

theorem div_layer (A : I → J → ℤ) (y : W)
    (hy : ∀ a, Layer (safe r) (fun _ => 1) 1 d (y a)) :
    Layer (safe r) (fun _ => 1) 0 d (divg A r y) := by
  rw [divg_apply]
  refine layer_sum fun a => ?_
  rw [rise_apply]
  refine layer_sum fun i => ?_
  intro m hm
  exact up_layer (i,a.2) (hy a) m (by
    intro hz
    rw [Pi.smul_apply,hz,smul_zero] at hm
    exact hm rfl)

theorem lap_closed (A : I → J → ℤ) (r : ℕ) {y : W} (h : CurlFree (forms A) y) :
    lap A r y = fun a => act (forms A a) (divg A r y) := by
  funext a
  rw [lap_apply, grad_act]
  refine add_eq_left.mpr (sum_eq_zero fun b _ => ?_)
  rw [← grad_act, ← grad_act, h b a, sub_self, map_zero]

end ABCHeight.Mixed.Row
