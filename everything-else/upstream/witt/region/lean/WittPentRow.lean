import WittPentLeft
import WittPentRight
import WittPentBase

/-! # The polynomial formula common to both intervals -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open Finset MvPolynomial
variable {k : Type*} [Field k] {p r u v : ℕ}

def row {A : Type*} [CommRing A] (p r u v : ℕ) (Y Q G z U V : A) :=
  correction p u Y Q (G^r-Y*Q^3) (G^(2*p-r*u))
    (G^(2*p-r*u-1)*lastDigit p v z U V)

lemma row_map {A B : Type*} [CommRing A] [CommRing B] (ϕ : A →+* B)
    (p r u v : ℕ) (Y Q G z U V : A) :
    ϕ (row p r u v Y Q G z U V) =
      row p r u v (ϕ Y) (ϕ Q) (ϕ G) (ϕ z) (ϕ U) (ϕ V) := by
  rw [row,row,correction_map,map_mul ϕ _ (lastDigit p v z U V),lastDigit_map]
  simp only [map_sub,map_mul,map_pow]

lemma lastDigit_zero {A : Type*} [CommRing A] {z U V : A} (h : fine p v = 0) :
    lastDigit p v z U V = 0 := by
  rw [lastDigit,h,range_zero,sum_empty,mul_zero]

def firstLeft (p u v : ℕ) : MP k :=
  X 3 - row p 2 u v 1 (X 1 ^p) (X 2) (z0 p) (X 1) (lowV p)

def firstRight (p : ℕ) [Fact p.Prime] (u v : ℕ) : MP k :=
  inv p 3 - row p 2 u v 1 (lowU p ^p) (inv p 2) (z0 p) (lowU p) (X 1)

def midLeft (p : ℕ) [Fact p.Prime] (u v : ℕ) : MP k :=
  leftB p - row p 3 u v (X 2) (lowV p ^p) (leftW p) (z0 p) (X 1) (lowV p)

def midRight (p : ℕ) [Fact p.Prime] (u v : ℕ) : MP k :=
  targetB p - row p 3 u v (inv p 2) (X 1 ^p) (rightW p) (z0 p) (lowU p) (X 1)

variable [Fact p.Prime] [CharP k p] [Infinite k]

lemma first_twin : Twin p (firstLeft p u v : MP k) (firstRight p u v) := by
  intro Z V H
  rw [firstLeft,firstRight,map_sub,map_sub,row_map,row_map,map_one,map_one,map_pow,map_pow,
    inv_eval (by decide : 3 < 4) Z V H,inv_eval (by decide : 2 < 4) Z V H,
    twin_z0 Z V H,twin_U Z V H,twin_V Z V H]

lemma mid_twin : Twin p (midLeft p u v : MP k) (midRight p u v) := by
  intro Z V H
  rw [midLeft,midRight,map_sub,map_sub,row_map,row_map,map_pow,map_pow,twin_B Z V H,
    inv_eval (by decide : 2 < 4) Z V H,twin_z0 Z V H,twin_W Z V H,twin_U Z V H,twin_V Z V H]

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma first_axis (hu : u < p) (t : k) : eval (axis t) (firstLeft p u v) = t := by
  have hp := Nat.zero_lt_of_lt hu
  rw [firstLeft,map_sub,row_map]
  simp [axis,z0,lowV,row,correction,lastDigit,zero_pow hp.ne',
    zero_pow (by omega : 2*p-2*u ≠ 0)]

omit [CharP k p] [Infinite k] in
lemma mid_axis (t : k) : eval (axis t) (midLeft p u v) = t := by
  have hp := (Fact.out : p.Prime).pos
  rw [midLeft,map_sub,row_map,leftB_axis,leftW_axis]
  have hs : ∀ j ∈ range (cut p u), u-j ≠ 0 := by
    intro j hj
    have := (mem_range.mp hj).trans_le (show cut p u ≤ u from Nat.sub_le ..)
    omega
  simp [axis,z0,lowV,row,correction,lastDigit,zero_pow hp.ne']
  right
  apply Finset.sum_eq_zero
  intro j hj
  rw [zero_pow (hs _ hj)]
  simp

end ABCHeight.WittArc.Pent
