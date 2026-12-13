import Mathlib

namespace GaussianNinth

/-- Abstract nonarchimedean obstruction: the two nonzero summands of the
Padé identity have distinct orders, hence cannot cancel. -/
theorem valuation_gap {R : Type*} [CommRing R] (ord : R → ℕ)
    (ord_neg : ∀ a, ord (-a) = ord a) (a c : R) (j l : ℕ)
    (ha : ord a = 8*l) (hc : ord c = 227+256*j) : a+c ≠ 0 := by
  intro h
  have he : a = -c := eq_neg_of_add_eq_zero_left h
  have hv := congrArg ord he
  rw [ord_neg, ha, hc] at hv
  omega

def P (z m : R) [CommRing R] : R :=
  21*z^2+(-672*m^2-960*m-160)*z+m^4-15*m^3+210*m^2+1050*m+525

def remainder (z m : R) [CommRing R] : R :=
  (-672*m-960)*z^7+(m^3-15*m^2+210*m+1050)*z^6-672*z^5+
    (m^2-15*m+210)*z^4+(m-15)*z^2+1

theorem jet {R : Type*} [CommRing R] (z m : R) :
    z^8*P z m = (z-1)^8*(21*z^2+8*z+1)+(m*z^2-1)*remainder z m := by
  unfold P remainder
  ring

theorem remainder_residue : remainder (1 : ZMod 29) 1 = 24 := by decide
theorem leading_residue : 21*(1 : ZMod 29)^2+8*1+1 = 1 := by decide

/-- The gap certificate applies directly to the value of P over any
commutative ring with the specified orders of the two jet summands. -/
theorem pade_nonzero {R : Type*} [CommRing R] (ord : R → ℕ)
    (ord_neg : ∀ a, ord (-a) = ord a) (z m : R) (j l : ℕ)
    (ha : ord ((z-1)^8*(21*z^2+8*z+1)) = 8*l)
    (hc : ord ((m*z^2-1)*remainder z m) = 227+256*j) : P z m ≠ 0 := by
  intro h
  apply valuation_gap ord ord_neg _ _ j l ha hc
  rw [← jet, h, mul_zero]

end GaussianNinth

namespace GaussianNinth
def p72Terms : List (ℕ × ℕ × ℕ) :=
  [(125706000, 0, 0),
   (51219200, 1, 0),
   (8404760, 2, 0),
   (126727020, 2, 1),
   (9408, 3, 0),
   (51539072, 3, 1),
   (595, 4, 0),
   (8474375, 4, 1),
   (81004000, 0, 1),
   (19522300, 0, 2),
   (1567500, 0, 3),
   (649740, 0, 4),
   (21420, 0, 5),
   (357, 0, 6),
   (7, 0, 7),
   (150640000, 1, 1),
   (5940480, 1, 2),
   (5445440, 1, 3),
   (1782144, 1, 4),
   (159936, 1, 5),
   (85292284, 2, 2),
   (13089874, 2, 3),
   (5141070, 2, 4),
   (153039040, 3, 2)]
def p2Terms : List (ℕ × ℕ × ℕ) :=
  [(21, 2, 0),
   (672, 1, 2),
   (960, 1, 1),
   (160, 1, 0),
   (1, 0, 4),
   (15, 0, 3),
   (210, 0, 2),
   (1050, 0, 1),
   (525, 0, 0)]

/-- Endpoint weights, in units of 1/36, for t=3/4 and t=7/9. -/
def maxWeight36 (i j : ℕ) := max (27*i+18*j) (28*i+16*j)

def weightedTerm (a : ℕ × ℕ × ℕ) : ℕ :=
  let (c,i,j) := a
  let saving := min 12 (227 * (128 - maxWeight36 i j) / 72)
  c * 14^j * 29^(12-saving)

theorem p72_weights : ∀ a ∈ p72Terms, maxWeight36 a.2.1 a.2.2 ≤ 128 := by decide
theorem p72_sum : (p72Terms.map weightedTerm).sum ≤ 118641584 * 29^12 := by decide
theorem p2_sum : (p2Terms.map (fun a => a.1 * 14^a.2.2)).sum = 281294 := by decide
theorem p2_weights : ∀ a ∈ p2Terms,
    max (7*a.2.1+4*a.2.2) (8*a.2.1+2*a.2.2) ≤ 16 := by decide

end GaussianNinth

namespace GaussianNinth
variable {R : Type*} [CommRing R]

def P72 (z m : R) : R :=
  (8474375 * m + 595) * z ^ 4 + (-153039040 * m ^ 2 - 51539072 * m - 9408) * z ^ 3 + (5141070 * m ^ 4 - 13089874 * m ^ 3 + 85292284 * m ^ 2 + 126727020 * m - 8404760) * z ^ 2 + (-159936 * m ^ 5 - 1782144 * m ^ 4 - 5445440 * m ^ 3 - 5940480 * m ^ 2 + 150640000 * m + 51219200) * z + (7 * m ^ 7 - 357 * m ^ 6 + 21420 * m ^ 5 + 649740 * m ^ 4 - 1567500 * m ^ 3 + 19522300 * m ^ 2 - 81004000 * m - 125706000)

def Q72_0 (z : R) : R :=
  595 * z ^ 2 + 112 * z + 7

def Q72_1 (z : R) : R :=
  8474375 * z ^ 9 + 7781553 * z ^ 8 + 3236016 * z ^ 7 + 404544 * z ^ 6 + 207270 * z ^ 5 - 57414 * z ^ 4 + 10878 * z ^ 3 + 770 * z ^ 2 - 343 * z - 49

def R72 (z m : R) : R :=
  (-153039040) * z ^ 13 + (5141070 * m ^ 2 - 13089874 * m + 85292284) * z ^ 12 + (-159936 * m ^ 3 - 1782144 * m ^ 2 - 5445440 * m - 5940480) * z ^ 11 + (7 * m ^ 5 - 357 * m ^ 4 + 21420 * m ^ 3 + 649740 * m ^ 2 + 8714640 * m - 6657448) * z ^ 10 + (-319872 * m ^ 2 - 3564288 * m - 10890880) * z ^ 9 + (14 * m ^ 4 - 714 * m ^ 3 + 42840 * m ^ 2 + 1299480 * m + 12288210) * z ^ 8 + (-479808 * m - 5346432) * z ^ 7 + (21 * m ^ 3 - 1071 * m ^ 2 + 64260 * m + 1949220) * z ^ 6 + (-639744) * z ^ 5 + (28 * m ^ 2 - 1428 * m + 85680) * z ^ 4 + (35 * m - 1785) * z ^ 2 + 42

theorem P72_taylor_identity (z m : R) :
    z ^ 14 * P72 z m =
      (z - 1) ^ 16 * Q72_0 z + (m * z ^ 2 - 1) * (z - 1) ^ 7 * Q72_1 z +
      (m * z ^ 2 - 1) ^ 2 * R72 z m := by
  dsimp only [P72, Q72_0, Q72_1, R72]
  ring


theorem p72_residue : P72 (1 : ZMod 2) 0 = 1 := by decide
end GaussianNinth

namespace GaussianNinth

theorem regime_one_finish (k b : ℕ) (hb : 227 ≤ b)
    (h : 9 * min (16*k) (min (b+7*k) (2*b)) < 16*b+56) : 9*k ≤ b+7 := by
  omega

theorem regime_two_finish (k b : ℕ) (hb : 227 ≤ b)
    (h : 9 * min (8*k) b < 8*b+36) : 9*k ≤ b+7 := by omega

theorem regime_three_finish (k b : ℕ) (hb : 227 ≤ b)
    (h : 9 * min k b < b+8) : 9*k ≤ b+7 := by omega

end GaussianNinth

namespace GaussianNinth
theorem first_constant : (118641584 : ℕ)^9 < 29^56 := by decide
theorem second_constant : (281294 : ℕ) < 29^4 := by decide
theorem third_constant : (15 : ℕ)^9 < 29^8 := by decide
end GaussianNinth
