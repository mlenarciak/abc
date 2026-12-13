module

/- A dimension-independent cost of joining two rank profiles forces
   the same cut to compute the price on every tensor. -/

public import CutLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ABCHeight.CutPrice.Law

open Finset

variable {α T : Type} [Fintype α] [DecidableEq α]

private theorem bounded_scales (x C : ℝ) (h : ∀ n : ℕ, |(n:ℝ)*x| ≤ C) : x = 0 := by
  by_contra hx
  have hp := abs_pos.mpr hx
  obtain ⟨n,hn⟩ := exists_nat_gt (C/|x|)
  have hh := h n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at hh
  exact ((div_lt_iff₀ hp).mp hn).not_ge hh

variable (P : Law α T)

/-- Multiplicativity and the dimension-independent direct-sum tolerance
imply exact preservation of positive parts for every profile delta. -/
public theorem positive_part (hj : P.BoundedJoin)
    {x : Cut α → ℝ} {a : ℝ} (hd : P.Delta x a) :
    max a 0 = ∑ i, P.weight i * max (x i) 0 := by
  obtain ⟨C,hC,join⟩ := hj
  apply sub_eq_zero.mp
  apply bounded_scales _ (C + (∑ i, |P.weight i|)*C)
  intro n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨X,Y,hr,hp⟩ := hd.scale n
  obtain ⟨Z,hz,ph⟩ := join X Y
  have hprice : max (P.price X) (P.price Y) = P.price Y + n*max a 0 := by
    rw [add_comm,← sub_eq_iff_eq_add,← max_sub_sub_right,hp,sub_self,
        mul_max_of_nonneg _ _ hn,mul_zero]
  have hcut (i : Cut α) :
      max (P.rank X i) (P.rank Y i) = P.rank Y i + n*max (x i) 0 := by
    rw [add_comm,← sub_eq_iff_eq_add,← max_sub_sub_right,hr i,sub_self,
        mul_max_of_nonneg _ _ hn,mul_zero]
  have hw :
      |P.price Z-(P.price Y+n*(∑ i, P.weight i * max (x i) 0))| ≤
        (∑ i, |P.weight i|)*C := by
    rw [P.linear_price Z,P.linear_price Y,mul_sum,← sum_add_distrib,← sum_sub_distrib,
      sum_mul]
    refine le_trans (abs_sum_le_sum_abs ..) (sum_le_sum fun i _ => ?_)
    rw [show P.weight i*P.rank Z i -
          (P.weight i*P.rank Y i+n*(P.weight i*max (x i) 0)) =
          P.weight i * (P.rank Z i - max (P.rank X i) (P.rank Y i)) by
            rw [hcut]; ring,abs_mul]
    exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
  rw [hprice,abs_sub_comm] at ph
  have hs := le_trans (abs_add_le ..) (add_le_add ph hw)
  convert hs using 2
  ring

public theorem weight_nonneg (hj : P.BoundedJoin) (i : Cut α) :
    0 ≤ P.weight i := by
  have h := P.positive_part hj (P.axis i 1 (Or.inl rfl))
  have p (j : Cut α) :
      max (if i = j then (1:ℝ) else 0) 0 = if i = j then (1:ℝ) else 0 := by
    split <;> simp
  simp [p,mul_ite] at h
  exact h

private theorem only_one (hj : P.BoundedJoin) (i j : Cut α) (hi : 0 < P.weight i)
    (hj' : 0 < P.weight j) : i = j := by
  by_contra neq
  have h := P.positive_part hj ((P.axis i 1 (Or.inl rfl)).add
    (P.axis j 1 (Or.inl rfl)).neg)
  have p (k : Cut α) :
      max ((if i = k then (1:ℝ) else 0) + -(if j = k then 1 else 0)) 0 =
        if i = k then 1 else 0 := by
    by_cases h : i = k
    · subst k; simp [Ne.symm (show i ≠ j from neq)]
    · by_cases g : j = k <;> simp [h,g]
  simp only [Pi.add_apply,Pi.neg_apply,mul_one,p] at h
  have le : max (P.weight i + -P.weight j) 0 < P.weight i :=
    max_lt (by linear_combination hj') hi
  exact le.ne (by simpa [mul_ite] using h)

/-- The price depends on a single, fixed cut. -/
public theorem single_cut (hj : P.BoundedJoin) :
    ∃ B, ∀ X, P.price X = P.rank X B := by
  have hp : 0 < ∑ i, P.weight i := by rw [P.total]; exact zero_lt_one
  have hex : ∃ i, 0 < P.weight i := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun i _ => h i)
  obtain ⟨i,hi⟩ := hex
  have zero (j) (ne : j ≠ i) : P.weight j = 0 :=
    le_antisymm (not_lt.mp fun h => ne (only_one P hj j i h hi)) (P.weight_nonneg hj j)
  have one : P.weight i = 1 := by
    rw [← P.total,sum_eq_single_of_mem i (mem_univ i) (fun j _ => zero j)]
  refine ⟨i,fun X => ?_⟩
  rw [P.linear_price,sum_eq_single_of_mem i (mem_univ i),one,one_mul]
  exact fun j _ ne => by rw [zero j ne,zero_mul]

#print axioms single_cut

end ABCHeight.CutPrice.Law
