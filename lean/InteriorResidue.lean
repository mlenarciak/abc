import Mathlib.Tactic

/-!
Finite row count in the sparse residue argument. The rows have
total degree k and X-powers from 0 to k+m, with the remaining
power of p allowed to be negative.
-/
namespace InteriorResidue
open Finset

/-- Twice the consecutive integer sum over the real numbers. -/
lemma sum_offsets (n : ℕ) :
    2 * ∑ i ∈ range n, (i : ℝ) = n*((n:ℝ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

/-- Write h = g + 1. Rounding up a negative exponent costs at most g. -/
lemma rounding (g j : ℕ) :
    ((g:ℝ)+1) * (↑((j+g)/(g+1)) : ℝ) ≤ j + g := by
  exact_mod_cast Nat.mul_div_le (j+g) (g+1)

def row (g : ℕ) (s b : ℝ) (k j : ℕ) :=
  s*((k:ℝ)-j) + ((g:ℝ)+1) * (↑((j-k+g)/(g+1)) : ℝ) - b*j

lemma positive (g : ℕ) (s : ℝ) (k : ℕ) :
    2*(∑ j ∈ range k, row g s 0 k j) = s*k*(k+1) := by
  have he : ∑ j ∈ range k, row g s 0 k j =
      ∑ j ∈ range k, s*((k:ℝ)-j) := by
    apply sum_congr rfl
    intro j hj
    have hjk : j - k = 0 := Nat.sub_eq_zero_of_le (mem_range.mp hj).le
    simp [row,hjk,Nat.div_eq_of_lt (show g < g+1 by omega)]
  rw [he,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  linear_combination -s * sum_offsets k

lemma negative (g : ℕ) (s : ℝ) (k m : ℕ) :
    2*(∑ j ∈ range (m+1), row g s 0 k (k+j))
      ≤ (1-s)*m*(m+1)+2*(m+1)*g := by
  have he : ∑ j ∈ range (m+1), row g s 0 k (k+j) ≤
      ∑ j ∈ range (m+1), ((1-s)*(j:ℝ)+g) := by
    apply sum_le_sum
    intro j _
    unfold row
    rw [Nat.add_sub_cancel_left]
    push_cast
    linarith [rounding g j]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h := sum_offsets (m+1)
  push_cast at h ⊢
  linear_combination (1-s) * h

theorem row_sum (g : ℕ) (s b : ℝ) (k m : ℕ) :
    2*(∑ j ∈ range (k+(m+1)), row g s b k j) ≤
    s*k*(k+1)+(1-s)*m*(m+1)+2*(m+1)*g
      - b*((k:ℝ)+m)*((k:ℝ)+m+1) := by
  have he : ∑ j ∈ range (k+(m+1)), row g s b k j =
      ∑ j ∈ range (k+(m+1)), (row g s 0 k j - b*j) := by
    simp [row]
  rw [he,sum_sub_distrib,← mul_sum,sum_range_add]
  have h := sum_offsets (k+(m+1))
  push_cast at h
  linarith [congrArg (fun z : ℝ => b*z) h,positive g s k,negative g s k m]

/-- Exact optimum of the leading quadratic, before rounding. -/
theorem pressure (s k m : ℝ) :
    s*k^2 + (1-s)*m^2 - s*(1-s)*(k+m)^2 = (k-(1-s)*(k+m))^2 := by
  ring

theorem row_sum_negative (g : ℕ) (s ε : ℝ) (k m : ℕ)
    (hs : 0 ≤ s) (ht : s ≤ 1)
    (hr : |(k:ℝ)-(1-s)*(k+m)| ≤ 1)
    (hN : 4*((g:ℝ)+1) ≤ ε*((k:ℝ)+m)) :
    ∑ j ∈ range (k+(m+1)), row g s (s*(1-s)+ε) k j < 0 := by
  have ha := sq_le_sq.mpr (show |(k:ℝ)-(1-s)*(k+m)| ≤ |(1:ℝ)| by simpa using hr)
  have hc := mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) k)
  have hd := mul_nonneg hs (Nat.cast_nonneg (α := ℝ) m)
  have hz := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ht))
    (show 0 ≤ (k:ℝ)+m by positivity)
  have hM := mul_le_mul_of_nonneg_right hN (show 0 ≤ (k:ℝ)+m+1 by positivity)
  have hk : 0 ≤ (g:ℝ)*k := by positivity
  have hm : 0 ≤ (g:ℝ)*m := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) g,pressure s k m, row_sum g s (s*(1-s)+ε) k m,
    Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) m]

end InteriorResidue
#print axioms InteriorResidue.row_sum
#print axioms InteriorResidue.pressure
#print axioms InteriorResidue.row_sum_negative
