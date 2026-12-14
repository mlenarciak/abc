import WittArcL
import Mathlib.RingTheory.WittVector.Truncated

/-! # Clearing the reciprocal denominator on the projective Witt arc -/

noncomputable section

namespace ABCHeight.WittArc

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k l : Type*} [CommRing k] [CommRing l]
  [CharP k p] [CharP l p]

theorem truncate_ppow (h : ℕ) :
    truncate (h+1) ((p : WittVector p k)^(h+1)) = 0 := by
  apply (mem_ker_truncate _ _).mpr
  exact fun _ hj => coeff_p_pow_eq_zero _ _ hj.ne

theorem truncate_pow_zero (h : ℕ) (E : WittVector p k) (hE : E.coeff 0 = 0) :
    truncate (h+1) (E^(h+1)) = 0 := by
  let T := drop E
  have he : E^(h+1) = verschiebung (T^(h+1) * (p : WittVector p k)^h) := by
    calc
      E^(h+1) = E * E^h := pow_succ' E h
      _ = verschiebung (T * WittVector.frobenius (E^h)) := by
        rw [verschiebung_mul_frobenius, show verschiebung T = E from V_drop E hE]
      _ = _ := by
        rw [map_pow, ← V_drop E hE, frobenius_verschiebung, mul_pow, ← mul_assoc]
        change verschiebung (T * T^h * (p : WittVector p k)^h) = _
        rw [← pow_succ']
  apply (mem_ker_truncate _ _).mpr
  rw [he]
  rintro (_|j) hj
  · exact verschiebung_coeff_zero _
  · rw [verschiebung_coeff_succ]
    exact mul_pow_charP_coeff_zero _ (Nat.lt_of_succ_lt_succ hj)

theorem F_map (f : k →+* l) (W : WittVector p k) :
    WittVector.map f (WittVector.frobenius W) =
      WittVector.frobenius (WittVector.map f W) := by
  ext j
  rw [map_coeff, coeff_frobenius_charP, coeff_frobenius_charP, map_coeff, map_pow]

/-- The residue of the denominator and its complementary Witt vector. -/
def arcA (t : k) (R : WittVector p k) : k := 1 + t * R.coeff 0

def arcD (t : k) (R : WittVector p k) : WittVector p k :=
  1 + (teichmuller p t - p) * R

def arcE (t : k) (R : WittVector p k) : WittVector p k :=
  teichmuller p (arcA t R) - arcD t R

/-- A geometric series clearing the denominator in length h+1.
The remainder fixes the special fiber even above that length. -/
def arcN (h : ℕ) (t : k) (R : WittVector p k) : WittVector p k :=
  (∑ j ∈ Finset.range (h+1), (arcE t R)^j * (teichmuller p (arcA t R))^(h-j)) +
    (arcE t R)^(h+1) * B (WittVector.frobenius R)

def arcDiff (h : ℕ) (t : k) (R : WittVector p k) : WittVector p k :=
  teichmuller p (t * arcA t R ^ h) - arcN h t R * (teichmuller p t - p)

def arcY (h : ℕ) (t : k) (R : WittVector p k) : WittVector p k :=
  drop (arcDiff h t R)

omit hp [CharP k p] in
theorem arcA_zero (R : WittVector p k) : arcA 0 R = 1 := by
  rw [arcA, zero_mul, add_zero]

theorem arcY_map (f : k →+* l) (h : ℕ) (t : k) (R : WittVector p k) :
    WittVector.map f (arcY h t R) = arcY h (f t) (WittVector.map f R) := by
  simp only [arcY, drop_map, arcDiff, arcN, arcE, arcD, arcA, map_coeff,
    map_add, map_sub, map_mul, map_one, map_natCast, map_pow, map_teichmuller, map_sum,
    B_map, F_map]

theorem arcE_coeff_zero (t : k) (R : WittVector p k) : (arcE t R).coeff 0 = 0 := by
  let c : WittVector p k →+* k := constantCoeff
  have hc : c p = 0 := coeff_p_zero p k
  change c (arcE t R) = 0
  rw [arcE, arcD, map_sub, map_add, map_one, map_mul, map_sub, hc, sub_zero]
  change arcA t R - (1 + t * R.coeff 0) = 0
  exact sub_self _

theorem arcN_coeff_zero (h : ℕ) (t : k) (R : WittVector p k) :
    (arcN h t R).coeff 0 = arcA t R ^ h := by
  let c : WittVector p k →+* k := constantCoeff
  have hE : c (arcE t R) = 0 := arcE_coeff_zero _ _
  change c (arcN h t R) = _
  rw [arcN, map_add, map_mul, map_pow, hE, zero_pow (Nat.succ_ne_zero _), zero_mul,
    add_zero, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, Nat.sub_zero, map_pow]
    rfl
  · intro j _ hj
    rw [map_mul, map_pow, hE, zero_pow hj, zero_mul]
  · intro nh
    exact (nh (Finset.mem_range.mpr (Nat.succ_pos h))).elim

theorem arcDiff_coeff_zero (h : ℕ) (t : k) (R : WittVector p k) :
    (arcDiff h t R).coeff 0 = 0 := by
  let c : WittVector p k →+* k := constantCoeff
  have hc : c p = 0 := coeff_p_zero p k
  change c (arcDiff h t R) = _
  rw [arcDiff, map_sub, map_mul c, map_sub, hc, sub_zero]
  change t * arcA t R ^ h - (arcN h t R).coeff 0 * t = 0
  rw [arcN_coeff_zero, mul_comm, sub_self]

theorem arcN_mul_arcD (h : ℕ) (t : k) (R : WittVector p k) :
    arcN h t R * arcD t R =
      teichmuller p (arcA t R) ^ (h+1) +
        arcE t R ^ (h+1) * (B (WittVector.frobenius R) * arcD t R - 1) := by
  have he := geom_sum₂_mul (arcE t R) (teichmuller p (arcA t R)) (h+1)
  have he' : arcE t R - teichmuller p (arcA t R) = -arcD t R := by
    rw [arcE, sub_right_comm, sub_self, zero_sub]
  rw [he', mul_neg] at he
  simp only [Nat.add_sub_cancel] at he
  unfold arcN
  linear_combination -he

theorem arcN_zero (h : ℕ) (R : WittVector p k) :
    arcN h 0 R = B (WittVector.frobenius R) := by
  have hd : arcD 0 R = 1 - verschiebung (WittVector.frobenius R) := by
    rw [arcD, teichmuller_zero, zero_sub, neg_mul, verschiebung_frobenius, mul_comm, sub_eq_add_neg]
  have he := arcN_mul_arcD h 0 R
  rw [hd, B_mul, sub_self, mul_zero, add_zero, arcA_zero, map_one, one_pow] at he
  exact B_unique _ _ he

theorem arcY_zero (h : ℕ) (R : WittVector p k) :
    arcY h 0 R = WittVector.frobenius (B (WittVector.frobenius R)) := by
  apply verschiebung_injective p k
  rw [arcY, V_drop _ (arcDiff_coeff_zero _ _ _), verschiebung_frobenius, arcDiff, zero_mul,
    teichmuller_zero, zero_sub, zero_sub, mul_neg, neg_neg, arcN_zero]

end ABCHeight.WittArc
