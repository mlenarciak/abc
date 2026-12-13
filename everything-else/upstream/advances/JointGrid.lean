module
public import JointLaw
import all JointLaw
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace OAI.NumberTheory.ABC.Count.Joint

open Finset Real Maximum

variable {P : Law}

lemma hit_alt (u x : ℝ) : hit u x = 0 ∨ hit u x = 1 := by
  unfold hit
  split <;> simp

lemma miss_alt (u x : ℝ) : miss u x = 0 ∨ miss u x = 1 := by
  unfold miss hit
  split <;> simp

lemma mixed (h : Good P) {u v : ℝ} (hu : -1.09 ≤ u) (hu' : u ≤ 5)
    (hv : -1.09 ≤ v) (hv' : v ≤ 5) :
    0.0555^2 * exp (-(u+v)) ≤ P (fun x y => hit u x * hit v y) := by
  rw [h.indep,neg_add, exp_add]
  have hw := h.low u hu hu'
  have hz := h.low v hv hv'
  linarith only [mul_le_mul hw hz (by positivity) (le_trans (by positivity) hw)]

lemma mixed_alt (u v x y : ℝ) :
    hit u x * hit v y = 0 ∨ hit u x * hit v y = 1 := by
  rcases hit_alt u x with a|a <;> simp [a,hit_alt v y]

lemma grid {n : ℕ} {d : ℝ} (hd : 0 ≤ d) (h : Good P) (F : ℕ → ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ)
    (hf : ∀ i x y, F i x y = 0 ∨ F i x y = 1)
    (hg : ∀ x y, 0 ≤ g x y)
    (hfg : ∀ i ∈ Icc 1 n, ∀ j ∈ Icc 1 n, i ≤ j → ∀ x y,
      F i x y = 1 → F j x y = 1 → (j+1-i:ℝ)*d ≤ g x y) :
    d * (∑ i ∈ Icc 1 n, P (F i)) ≤ P g := by
  rw [← map_sum,← smul_eq_mul,← map_smul]
  refine h.mono ?_
  intro x y
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.sum_apply]
  let S := (Icc 1 n).filter fun i => F i x y = 1
  have hh : ∑ i ∈ Icc 1 n, F i x y = S.card := by
    unfold S
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    rcases hf i x y with hi|hi <;> simp [hi]
  rw [hh]
  by_cases hs : S.Nonempty
  · let i := S.min' hs
    let j := S.max' hs
    have hi : i ∈ S := S.min'_mem hs
    have hj : j ∈ S := S.max'_mem hs
    have hij := S.min'_le j hj
    have hS : S ⊆ Icc i j := fun k hk =>
      mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩
    have hc := card_le_card hS
    rw [Nat.card_Icc] at hc
    have ht : (S.card:ℝ) ≤ ((j+1-i:ℕ):ℝ) := Nat.cast_le.mpr hc
    rw [Nat.cast_sub (by change i ≤ j at hij;omega),Nat.cast_add_one] at ht
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right ht hd).trans
      (hfg i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij x y
        (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,mul_zero]
  exact hg x y

lemma grid_rate (n : ℕ) :
    199 * (1-exp (-(n/200:ℝ))) ≤ ∑ j ∈ Icc 1 n, exp (-(j/200:ℝ)) := by
  let F (i : ℕ) := exp (-(i/200:ℝ))
  have hs : ∑ j ∈ Icc 1 n, (F (j-1) - F j) = 1-exp (-(n/200:ℝ)) := by
    have h : ∑ j ∈ Icc 1 n, (F (j-1) - F j) = ∑ n ∈ range n, (F n - F (n+1)) := by
      refine sum_bij' (fun e _ => e-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_
      · intro e he; rw [mem_Icc] at he; rw [mem_range]; omega
      · intro n hn; rw [mem_range] at hn; rw [mem_Icc]; omega
      · intro e he; rw [mem_Icc] at he; omega
      · intros;omega
      · intro e he
        rw [Nat.sub_add_cancel (mem_Icc.mp he).1]
    rw [h, sum_range_sub']
    simp [F]
  have hh (j : ℕ) (hj : j ∈ Icc 1 n) : 199*(F (j-1)-F j) ≤ F j := by
    have he : exp (-(1/200))*F (j-1) = F j := by
      unfold F
      rw [← exp_add,Nat.cast_sub (mem_Icc.mp hj).1,Nat.cast_one]
      congr 1;ring
    linarith only [he, mul_le_mul_of_nonneg_right (add_one_le_exp (-(1/200)))
      (show 0 ≤ F (j-1) from (exp_pos _).le)]
  have hw := sum_le_sum hh
  rw [← mul_sum,hs] at hw
  exact hw

end OAI.NumberTheory.ABC.Count.Joint
