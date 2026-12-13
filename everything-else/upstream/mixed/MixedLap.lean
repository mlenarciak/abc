module
public import MixedCross
public import MixedInteger

/-! The integral square Laplace operator. -/

@[expose] public section
noncomputable section
namespace ABCHeight.Mixed.Row
open Finset
variable {I J C R : Type} [Fintype I] [Fintype C] [CommRing R]
local notation "V" => Vec (I × C) R
local notation "W" => (J × C → V)

def grad (A : I → J → ℤ) (a : J × C) : V →ₗ[R] V :=
  ∑ i, (A i a.1 : R) • down (i,a.2)

def rise (A : I → J → ℤ) (r : ℕ) (a : J × C) : V →ₗ[R] V :=
  ∑ i, (A i a.1 : R) • up r (i,a.2)

omit [Fintype C] in
theorem grad_apply (A : I → J → ℤ) (a : J × C) (v : V) :
    grad A a v = ∑ i, (A i a.1 : R) • down (i,a.2) v := by
  simp only [grad, LinearMap.sum_apply, LinearMap.smul_apply]

theorem rise_apply (A : I → J → ℤ) (r : ℕ) (a : J × C) (v : V) :
    rise A r a v = ∑ i, (A i a.1 : R) • up r (i,a.2) v := by
  simp only [rise, LinearMap.sum_apply, LinearMap.smul_apply]

variable [Fintype J]

def divg (A : I → J → ℤ) (r : ℕ) : W →ₗ[R] V :=
  ∑ a, (rise A r a).comp (LinearMap.proj a)

theorem divg_apply (A : I → J → ℤ) (r : ℕ) (y : W) :
    divg A r y = ∑ a, rise A r a (y a) := by
  simp only [divg, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

def lap (A : I → J → ℤ) (r : ℕ) : W →ₗ[R] W :=
  LinearMap.pi fun a =>
    (grad A a).comp (divg A r) +
    ∑ b, (rise A r b).comp
      ((grad A b).comp (LinearMap.proj a) - (grad A a).comp (LinearMap.proj b))

theorem lap_apply (A : I → J → ℤ) (r : ℕ) (y : W) (a : J × C) :
    lap A r y a = grad A a (divg A r y) +
      ∑ b, rise A r b (grad A b (y a) - grad A a (y b)) := by
  simp only [lap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sub_apply]

section natural
variable {S : Type} [CommRing S]

omit [Fintype J] [Fintype C] in
theorem grad_map (f : R →+* S) (A : I → J → ℤ) (a : J × C) (v : V) :
    grad A a (fun m => f (v m)) = fun m => f (grad A a v m) := by
  funext m
  simp only [grad_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, down_apply, map_sum,
    map_mul, map_intCast]

omit [Fintype J] in
theorem rise_map (f : R →+* S) (A : I → J → ℤ) (r : ℕ) (a : J × C) (v : V) :
    rise A r a (fun m => f (v m)) = fun m => f (rise A r a v m) := by
  funext m
  simp only [rise_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, up_apply, map_sum,
    map_mul, map_sub, map_add, map_one, map_natCast, map_intCast]

theorem divg_map (f : R →+* S) (A : I → J → ℤ) (r : ℕ) (y : W) :
    divg A r (fun a m => f (y a m)) = fun m => f (divg A r y m) := by
  funext m
  simp only [divg_apply, Finset.sum_apply, rise_map, map_sum]

theorem lap_map (f : R →+* S) (A : I → J → ℤ) (r : ℕ) (y : W) :
    lap A r (fun a m => f (y a m)) = fun a m => f (lap A r y a m) := by
  funext a m
  have hs (b : J × C) :
      (fun d => f (grad A b (y a) d)) - (fun d => f (grad A a (y b) d)) =
        fun d => f ((grad A b (y a) - grad A a (y b)) d) := by
    funext d
    rw [Pi.sub_apply, Pi.sub_apply, map_sub]
  simp only [lap_apply, divg_map, grad_map, hs, rise_map, Pi.add_apply, Finset.sum_apply,
    map_add, map_sum]

end natural
end ABCHeight.Mixed.Row
