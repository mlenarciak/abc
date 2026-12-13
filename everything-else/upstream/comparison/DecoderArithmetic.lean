module

/- Scalar consequences for the explicit marked-position example. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ABCHeight.Decoder

/-- Dimension of a marked row space in an adapted basis. The two
spaces have dimensions u,c and their intersection has dimension t. -/
@[expose] public def marked (m u c t : ℕ) : ℕ :=
  (u^m-(u-t)^m)+m*(c-t)*u^(m-1)

public theorem marked_subset {m u c : ℕ} : marked m u c c ≤ u^m := by
  simp [marked]

/-- An independent upper bound by the sum of the m summand ranks. -/
public theorem marked_le {u c : ℕ} (m : ℕ) :
    m*c ≤ u → m*(c*u^(m-1)) ≤ u^m := by
  intro h
  rcases m with _|m
  · simp
  · rw [← mul_assoc, Nat.succ_sub_one,pow_succ']
    exact Nat.mul_le_mul_right _ h

/-- The non-overlap estimate for the M and AM cuts. -/
public theorem small_marked {m R D u c : ℕ}
    (hm : 3*m ≤ 2*R) (hu : 2*R*D ≤ u) (hc : c ≤ 3*D) :
    m*(c*u^(m-1)) ≤ u^m := by
  apply marked_le
  calc
    m*c ≤ m*(3*D) := Nat.mul_le_mul_left _ hc
    _ = 3*m*D := by ring
    _ ≤ 2*R*D := Nat.mul_le_mul_right _ hm
    _ ≤ u := hu

/-- Grouped error elimination. The marked prices at consecutive
lengths need only satisfy the deletion inequality. -/
public theorem eliminate {x prev u c e y z tag a w l L : ℝ}
    (drop : prev + u ≤ x)
    (actual : y ≤ x+a)
    (ideal : l + c+tag ≤ z)
    (mix : z ≤ max y (prev+e+w)+L) :
    l + c + tag ≤ x + max a (e+w-u) + L := by
  refine ideal.trans (mix.trans (add_le_add_left ?_ _))
  rw [add_max]
  exact max_le_max actual (by linear_combination drop)

/-- Specialization to the six integer distances in the paper. All
prices and logarithms here are in consistent units. -/
public theorem marked_gain {x prev u c e y z l M D A B C : ℝ}
    (drop : prev + u ≤ x)
    (actual : y ≤ x+30*(M+A))
    (ideal : l+c+34*M ≤ z)
    (mix : z ≤ max y (prev+e+36*M)+36*B)
    (lowU : 23*D ≤ u) (lowC : 23*D ≤ c)
    (highU : u ≤ 25*D+17*C) (highE : e ≤ 17*D+25*A)
    (ha : 0 ≤ A) (hd : M ≤ D) :
    4*M-2*D-17*C-30*A-36*B ≤ x-(l+u) := by
  have gap := eliminate drop actual ideal mix
  rw [max_eq_left (show e+36*M-u ≤ 30*(M+A) by
    linear_combination highE + lowU + 6*hd + 5*ha)] at gap
  linear_combination gap + lowC + highU

/-- Numeric threshold for D=6m. -/
public theorem threshold {m : ℕ} (hm : 2^67 ≤ m) :
    0 < 2 * Real.log (m:ℝ) - 19*Real.log 6 - 30*Real.log 3 - 36*Real.log 2 := by
  have h : (6:ℝ)^19 * 3^30 * 2^36 < ((m:ℝ))^2 := by
    have e : (6:ℕ)^19 * 3^30 * 2^36 < (2^67)^2 := by decide
    exact_mod_cast e.trans_le (Nat.pow_le_pow_left hm 2)
  have he := Real.log_lt_log (by norm_num) h
  rw [Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow,
      Real.log_pow,Real.log_pow,Real.log_pow] at he
  norm_num at he
  linear_combination he

#print axioms small_marked
#print axioms eliminate
#print axioms marked_gain
#print axioms threshold

end ABCHeight.Decoder
