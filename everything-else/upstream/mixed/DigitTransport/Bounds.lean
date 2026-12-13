module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Params

/-!
# A few convenient parameter bounds
-/

public section

namespace OAI.NumberTheory.ABC.DigitTransport.Params

open Real
variable (P : Params)

lemma k_base : exp ((P.s : ℝ) ^ 23) ≤ P.k :=
  (exp_le_exp.mpr (by
    have := P.s_pos
    refine le_trans (b := ((P.s:ℝ)^23 + (P.s:ℝ)^22)) (le_add_of_nonneg_right (by positivity)) ?_
    apply le_trans _ (le_mul_of_one_le_right (by have := P.W_pos; positivity) (packetScale_one _))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ P.one_le_W))
    exact le_mul_of_one_le_left (by positivity) (by norm_num))).trans P.k_lo


lemma s_pow : (P.s : ℝ) ^ 23 ≤ P.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.k_base)

lemma one_le_s : 1 ≤ (P.s : ℝ) := le_trans (by norm_num) P.s_lo

lemma s_le_k : (P.s : ℝ) ≤ P.k :=
  (le_self_pow₀ P.one_le_s (by decide)).trans P.s_pow

lemma one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.s_le_k

lemma s_large : (P.s : ℝ)^300 ≤ P.k := by
  refine le_trans ?_ P.k_base
  rw [← log_le_iff_le_exp (pow_pos P.s_pos _), log_pow, Nat.cast_ofNat]
  refine le_trans ?_ (pow_le_pow_right₀ P.one_le_s (by decide : 2 ≤ 23))
  rw [sq]
  exact mul_le_mul ((by norm_num : (300:ℝ) ≤ 10^10).trans P.s_lo)
    (log_le_self P.s_pos.le) (log_nonneg P.one_le_s) P.s_pos.le

lemma width_hyp : 40 * P.s ≤ P.k := by
  have h : 40 * (P.s:ℝ) ≤ P.k := by
    refine le_trans ?_ ((pow_le_pow_right₀ P.one_le_s (by decide : 2 ≤ 23)).trans P.s_pow)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (40:ℝ) ≤ 10^10).trans P.s_lo) P.s_pos.le
  exact_mod_cast h

lemma Q_lo : P.k ≤ P.Q := k_le_width (NeZero.pos _) _
lemma Q_hi : P.Q ≤ P.k^2 := by
  refine le_trans (width_le (NeZero.pos P.s) P.width_hyp) ?_
  rw [sq]
  exact Nat.mul_le_mul_right _ (le_trans (by omega) P.width_hyp)

lemma X_base : exp ((P.k:ℝ)^2) ≤ P.X := base_of_gap P.one_le_s P.X_pos P.X_lo

lemma k_pow_le : (P.k : ℝ) ^ 10000 ≤ P.X := by
  refine le_trans ?_ P.X_base
  rw [← log_le_iff_le_exp (by have := P.k_pos; positivity), log_pow, Nat.cast_ofNat]
  rw [sq]
  exact (mul_le_mul_of_nonneg_left (log_le_self P.k_pos.le) (by norm_num : (0:ℝ) ≤ 10000)).trans
    (mul_le_mul_of_nonneg_right ((by norm_num : (10000:ℝ) ≤ 10^10).trans
      (P.s_lo.trans P.s_le_k)) P.k_pos.le)

lemma k_le_X : (P.k : ℝ) ≤ P.X :=
  (le_self_pow₀ P.one_le_k (by decide)).trans P.k_pow_le

lemma one_le_X : 1 ≤ P.X := P.one_le_k.trans P.k_le_X

lemma X_le_H : P.X ≤ P.H :=
  P.H_eq.symm ▸ le_self_pow₀ P.one_le_X (by decide)

lemma one_le_H : 1 ≤ P.H := P.one_le_X.trans P.X_le_H

lemma two_le_Q : 2 ≤ P.Q := by
  have hk : (2 : ℝ) ≤ P.k := (le_trans (by norm_num) P.s_lo).trans P.s_le_k
  exact Nat.le_trans (by exact_mod_cast hk) P.Q_lo

lemma T_lo : (P.q : ℝ) ≤ P.T := by
  rw [P.T_eq, one_div_mul_eq_div]
  apply le_mul_of_one_le_left P.q_pos.le
  rw [one_le_div (mul_pos (by norm_num) P.s_pos)]
  refine le_trans ?_ (pow_le_pow_left₀ P.k_pos.le (Nat.cast_le.mpr P.Q_lo) 2)
  rw [sq]
  exact mul_le_mul ((by norm_num : (12000:ℝ) ≤ 10^10).trans (P.s_lo.trans P.s_le_k))
    P.s_le_k P.s_pos.le P.k_pos.le

lemma T_hi : (P.T : ℝ) ≤ P.H ^ 5 := by
  rw [P.T_eq, one_div_mul_eq_div, pow_succ' P.H]
  apply mul_le_mul _ P.q_hi P.q_pos.le P.H_pos.le
  have hu : (P.Q : ℝ) ≤ (P.k:ℝ)^2 := by exact_mod_cast P.Q_hi
  refine (div_le_self (pow_nonneg (Nat.cast_nonneg _) _)
    (one_le_mul_of_one_le_of_one_le (by norm_num) P.one_le_s)).trans ?_
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_right₀ P.one_le_k (by decide)).trans (P.k_pow_le.trans P.X_le_H)

lemma log_H : log P.H ≤ P.X := by
  rw [P.H_eq, log_pow]
  norm_num
  have hX : 10^10 ≤ P.X := (P.s_lo.trans P.s_le_k).trans P.k_le_X
  have h : log (P.X / 10000) ≤ P.X / 10000 := log_le_self (by positivity)
  rw [log_div P.X_pos.ne' (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 10000)]

/-- Collected parameter facts for automation (e.g.,
`scl only [P.bounds]`, with Transcendence.Arith.Scl imported). -/
lemma bounds :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    exp ((P.s : ℝ) ^ 23) ≤ P.k ∧
    exp ((P.k : ℝ) ^ 2) ≤ P.X ∧
    P.H = P.X ^ 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (12000 * (P.s : ℝ))) * (P.Q : ℝ)^2 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.Q ^ 2 ∧ P.k ≤ P.Q ∧ P.Q ≤ P.k ^ 2 ∧
    100 ≤ P.W ∧ P.W ≤ (P.s:ℝ) ∧ P.σ.W = P.W :=
  ⟨P.s_lo, P.k_base, P.X_base, P.H_eq, P.q_lo, P.q_hi, P.T_eq, rfl, rfl, P.Q_lo, P.Q_hi, P.W_lo, P.W_hi, rfl⟩

end OAI.NumberTheory.ABC.DigitTransport.Params
