import ABCHeight.Interpolation.Linearization

/-! # Independent power sums from independent slope functions -/
noncomputable section
namespace ABCHeight.Interpolation

open Finset MvPolynomial
open scoped Classical

variable {K T : Type*} [CommRing K]

def slope (n : ℕ) (a : K) := (n : K)*a^(n-1)

lemma slope_succ (n : ℕ) (a : K) : slope (n+1) a = slope n a * a + a^n := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    simp only [slope, Nat.succ_sub_one, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

lemma order_linear (n : ℕ) (a : K) {L : MP K} (h : Order 1 L) :
    Order 2 ((C a + L)^n - C (a^n) - C (slope n a)*L) := by
  induction n with
  | zero => simpa [slope] using (Order.zero (K:=K) 2)
  | succ n ih =>
    let E := (C a + L)^n - C (a^n) - C (slope n a)*L
    have he : Order 2 (E * (C a + L) + C (slope n a) * (L*L)) :=
      (ih.times (Order.trivial (C a + L))).plus ((h.times h).const_mul _)
    rw [pow_succ, pow_succ, slope_succ, map_add, map_mul, map_mul]
    convert he using 1
    unfold E
    ring

def linearCombination (s : Finset ℕ) (d : ℕ → K) : MP K := ∑ m ∈ s, C (d m) * X m

lemma linearCombination_order (s : Finset ℕ) (d : ℕ → K) :
    Order 1 (linearCombination s d) :=
  Order.finite _ _ (fun i _ => (Order.var i).const_mul _)

def rowPowers (s : Finset ℕ) (u : ℕ → ℕ) (w : ℕ → T → K) (x : ℕ → T) (i : ℕ) : MP K :=
  if i ∈ s then ∑ j ∈ range s.card, C (w i (x j)) * X j ^ u i else X (i+s.card)

def rowSlope (u : ℕ → ℕ) (w : ℕ → T → K) (i : ℕ) (x : T × K) : K :=
  w i x.1 * slope (u i) x.2

private lemma row_inverse {s : Finset ℕ} (u : ℕ → ℕ) (w : ℕ → T → K)
    (x : ℕ → T × K) (d : ℕ → ℕ → K) {i : ℕ} (hi : i ∈ s)
    (h : ∀ m, ∑ j ∈ range s.card, rowSlope u w i (x j) * d j m =
      if i = m then 1 else 0) :
    (∑ j ∈ range s.card, C (rowSlope u w i (x j)) * linearCombination s (d j)) = X i := by
  unfold linearCombination
  simp only [mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  simp only [← sum_mul, ← map_sum, h]
  rw [sum_eq_single_of_mem i hi]
  · simp
  intro m _ hne
  simp [hne.symm]

private lemma row_lift {s : Finset ℕ} (u : ℕ → ℕ) (w : ℕ → T → K)
    (x : ℕ → T × K) (d : ℕ → ℕ → K) {i : ℕ} (hi : i ∈ s)
    (h : ∀ m, ∑ j ∈ range s.card, rowSlope u w i (x j) * d j m =
      if i = m then 1 else 0)
    (A : ℕ → MP K) (hA : ∀ j ∈ range s.card,
      A j = C (x j).2 + linearCombination s (d j)) :
    Order 2 (aeval A (rowPowers s u w (fun j => (x j).1) i) -
      C (∑ j ∈ range s.card, w i (x j).1 * (x j).2 ^ u i) - X i) := by
  rw [rowPowers, ite_eq_left hi, map_sum, map_sum, ← row_inverse u w x d hi h,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine Order.finite _ _ fun j hj => ?_
  rw [map_mul, map_pow, aeval_C, aeval_X, hA j hj, map_mul, rowSlope, map_mul]
  rw [show algebraMap K (MP K) = C from rfl]
  convert (order_linear (u i) (x j).2
    (linearCombination_order s (d j))).const_mul (w i (x j).1) using 1
  ring

section Field

variable {L : Type*} [Field L] [Nonempty T]

/-- At marked samples chosen from free slope rows, power sums on s
extended by spare coordinates define an injective substitution. -/
theorem row_injective {s : Finset ℕ} {u : ℕ → ℕ} {w : ℕ → T → L}
    (h : FreeRows s (rowSlope u w)) :
    ∃ x : ℕ → T, ∀ P : MP L, P ≠ 0 → aeval (rowPowers s u w x) P ≠ 0 := by
  obtain ⟨x,d,hd⟩ := h.columns
  let A (j : ℕ) := if j < s.card then C (x j).2 + linearCombination s (d j)
    else (X (j-s.card) : MP L)
  let c (i : ℕ) := if i ∈ s then ∑ j ∈ range s.card, w i (x j).1 * (x j).2 ^ u i else 0
  refine ⟨fun j => (x j).1,fun P hn => linearization A c ?_ hn⟩
  intro i
  by_cases hi : i ∈ s
  · rw [show c i = _ from ite_eq_left hi]
    exact row_lift u w x d hi (hd i hi) A (fun j hj => ite_eq_left (mem_range.mp hj))
  · simpa [rowPowers, hi, c, A] using (Order.zero (K:=L) 2)

end Field
end ABCHeight.Interpolation
