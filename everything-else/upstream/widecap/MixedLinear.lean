module
public import MixedCodes

/-! The shared-cap criterion for the simultaneous block-linear operators. -/

@[expose] public section
noncomputable section

namespace ABCHeight.Mixed
open Finset Filter MvPolynomial OAI.NumberTheory.ABC.Polar

variable {I J : Type} {s p q : ℕ}

theorem weight_forms (K : Type) [Field K] [Fintype I] (A : I → J → ℤ)
    (w : Fin s → ℕ) (a : J × Fin s) :
    IsWeightedHomogeneous (fun x : I × Fin s => w x.2)
      (Row.forms A a : Poly _ K) (w a.2) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  rw [← MvPolynomial.C_mul']
  exact (isWeightedHomogeneous_X K (fun x : I × Fin s => w x.2) (i,a.2)).C_mul _

def admissible [Fintype I] (s p q : ℕ) (m : Mon (I × Fin s)) :=
  Row.safe (q-s-1) (high (stride p) m)

def budget (s p q n : ℕ) := n * q * p^(s-1) / 102

theorem length_ok (hs : 100 ≤ s) (hq : s^3 ≤ q) : 0 < (q-s-1) ∧ (q-s-1)+s < q := by
  have hh : 10000*s ≤ q := by
    have hh := Nat.pow_le_pow_left hs 2
    exact (show 10000*s ≤ s^3 by rw [pow_succ]; exact Nat.mul_le_mul_right _ hh).trans hq
  omega

variable [Fintype I]

theorem admissible_zero (s p q : ℕ) : admissible (I := I) s p q 0 := by
  intro i
  simp [Row.occ, high_apply]

theorem admissible_lower (s p q : ℕ) : Lower (admissible (I := I) s p q) :=
  Row.high_safe

theorem channel_bound (i : I) (hs : 100 ≤ s) (hq : s^3 ≤ q) (hp : 0 < p)
    {m : Mon (I × Fin s)} (h : admissible s p q m) :
    ∑ j : Fin s, m (i,j) * p ^ j.val < q * p ^ (s-1) := by
  let t : I × Fin s → ℕ := stride p
  let P := p ^ (s-1)
  have he (j : Fin s) :
      m (i,j) * p ^ j.val ≤ (high t m (i,j) + 1) * P := by
    have hs' : t (i,j) * p ^ j.val = P := stride_mul p (i,j)
    have ht : 0 < t (i,j) := pow_pos hp _
    have hl := Nat.mod_lt (m (i,j)) ht
    have he := Nat.mod_add_div (m (i,j)) (t (i,j))
    have hb : m (i,j) ≤ (high t m (i,j) + 1) * t (i,j) := by
      rw [high_apply, add_mul, one_mul, mul_comm _ (t (i,j))]
      omega
    exact (Nat.mul_le_mul_right _ hb).trans_eq (by rw [mul_assoc, hs'])
  refine lt_of_le_of_lt (sum_le_sum (fun j _ => he j)) ?_
  rw [← Finset.sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (Nat.add_le_add_right (h i) s) (length_ok hs hq).2)
    (pow_pos hp _)

theorem unsafe_cap (hs : 100 ≤ s) (hq : s^3 ≤ q) (hp : 0 < p)
    (x : I × Fin s) (m : Mon (I × Fin s)) :
    ¬ admissible s p q (Finsupp.single x (genCap p q x) + m) := by
  intro h
  have hh := channel_bound x.1 hs hq hp h
  apply hh.not_ge
  refine le_trans ?_ (single_le_sum (f := fun j : Fin s =>
      (Finsupp.single x (genCap p q x) + m) (x.1,j) * p ^ j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ x.2))
  rw [Prod.mk.eta, Finsupp.add_apply, Finsupp.single_eq_same]
  have hw : q * p^(s-1) = genCap p q x * p ^ x.2.val := by
    change q * p^(s-1) = q * stride p x * genWeight p x
    rw [mul_assoc, stride_mul]
  rw [hw]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

variable [Fintype J] [Nonempty I] {A : I → J → ℤ}

theorem linear_large (hA : Moments A) (hs : 100 ≤ s) (hq : s^3 ≤ q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Potentials (admissible s p q) (genWeight p) (genWeight p)
        (Row.forms A : J × Fin s → Poly (I × Fin s) (ZMod p))
        (budget s p q (Fintype.card I)) := by
  let n := Fintype.card I
  let m := Fintype.card J
  let H := n * (q-s-1) / 100
  have hh : 100 * H ≤ n * (q-s-1) := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  filter_upwards [Row.large_potentials (C := Fin s) hA (length_ok hs hq).1 hh] with p hp
  intro hi
  let P := p ^ (s-1)
  have ht (x : I × Fin s) : 0 < stride p x := pow_pos hi.out.pos _
  have ht' (x : J × Fin s) : 0 < stride p x := pow_pos hi.out.pos _
  have hr := lift_digits (B := fun a : J × Fin s => (Row.forms A a) ^ stride p a)
    (stride_mul p) ht (pow_pos hi.out.pos _)
    (scalar_cost n m s q P hs hq (card_inputs hA) (pow_pos hi.out.pos _))
    (linear_frobenius A) hp
  exact extract_all (stride p) ht' (stride_mul p) (admissible_lower s p q)
    (weight_forms _ A (fun h => p ^ h.val)) hr
      (by rw [Fintype.card_prod, Fintype.card_fin]; exact le_rfl)

#print axioms linear_large
end ABCHeight.Mixed
