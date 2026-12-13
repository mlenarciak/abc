module

/- Closed height estimates for the compressed channel schedule. -/

public import DigitParameters
import Mathlib.Algebra.Order.Floor.Semifield

public section
noncomputable section

namespace ABCHeight.Digits

open Real OAI.NumberTheory.ABC.DigitTransport

private lemma exple {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (one_le_exp hx))

private lemma gap_bound {s k : ℕ} (hs : 10^10 ≤ (s:ℝ)) (hk : 40 * s ≤ k) :
    gap s k ^ 200 ≤ exp (10^32 * (s:ℝ)^51 * (k:ℝ)^2) := by
  let Z := 40 * ((width s k ^ 2 : ℕ):ℝ) * (16000000000000000000000000 * (s:ℝ)^49)
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hp := one_le_exp hz
  have ht : (tests s k:ℝ) ≤ 2 * exp Z := exple hz
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hkn : 1 ≤ k := by
    have hs' : 1 ≤ s := by exact_mod_cast hs1
    omega
  have hn : 1 ≤ (k:ℝ) := by exact_mod_cast hkn
  have hg : gap s k ≤ exp (129 * s + Z) := by
    rw [gap,one_div,div_inv_eq_mul,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le)
    linarith only [hp,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) s),
      show 0 ≤ s * exp Z by positivity]
  refine (pow_le_pow_left₀ (gap_pos _ _).le hg 200).trans ?_
  rw [← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
  have hw : (width s k:ℝ) ≤ 20 * (s:ℝ) * k := by
    exact_mod_cast width_le (by exact_mod_cast hs1) hk
  have hw' : Z ≤ 40 * (20 * (s:ℝ) * k)^2 * (16000000000000000000000000 * (s:ℝ)^49) := by
    unfold Z
    rw [Nat.cast_pow]
    gcongr
  have h1 : (s:ℝ) ≤ (s:ℝ)^51 * (k:ℝ)^2 :=
    (le_self_pow₀ hs1 (by decide : 51 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn))
  linarith only [hw',h1,Nat.cast_nonneg (α:=ℝ) s]

private lemma width_fit {s : ℕ} (hs : 10^10 ≤ (s:ℝ)) : 40 * s ≤ digits s := by
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hk : 40 * (s:ℝ) ≤ (digits s:ℝ) := by
    refine le_trans ?_ ((add_one_le_exp _).trans (Nat.le_ceil (exp (exponent s))))
    have hb : 40 * (s:ℝ) ≤ (s:ℝ)^54 := by
      refine le_trans ?_ (pow_le_pow_right₀ hs1 (by decide : 2 ≤ 54))
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    unfold exponent
    linarith only [hb,one_le_pow₀ (n:=53) hs1,one_le_pow₀ (n:=54) hs1]
  exact_mod_cast hk

theorem cost_upper {s : ℕ} (hs : 10^10 ≤ (s:ℝ)) :
    cost s ≤ exp (exp (145 * 10^30 * (s:ℝ)^54)) := by
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have h0 : 0 < (s:ℝ) := zero_lt_one.trans_le hs1
  refine (gap_bound hs (width_fit hs)).trans (exp_le_exp.mpr ?_)
  have hf : 10^32 * (s:ℝ)^51 ≤ exp ((s:ℝ)^2) := by
    calc
      _ ≤ (s:ℝ)^4 * (s:ℝ)^51 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by norm_num : (10:ℝ)^32 ≤ (10^10)^4).trans (pow_le_pow_left₀ (by norm_num) hs _)
      _ ≤ _ := by
        rw [←pow_add,←log_le_iff_le_exp (by positivity),log_pow]
        norm_num
        rw [sq]
        exact mul_le_mul (by linarith) (log_le_self h0.le) (log_nonneg hs1) h0.le
  have hd : (digits s:ℝ) ≤ exp (1 + exponent s) := by
    rw [exp_add]
    exact (exple (show 0 ≤ exponent (s:ℝ) by unfold exponent; positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le)
  refine (mul_le_mul hf (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2)
    (sq_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,←exp_add,exp_le_exp,Nat.cast_ofNat]
  unfold exponent
  have h := mul_le_mul_of_nonneg_right hs (pow_nonneg h0.le 53)
  linarith only [h, pow_le_pow_right₀ hs1 (by decide : 2 ≤ 53), one_le_pow₀ (n:=53) hs1]

theorem cost_lower {s : ℕ} (hs : 10^10 ≤ (s:ℝ)) :
    exp (exp (10^32 * (s:ℝ)^54)) ≤ cost s := by
  let k := digits s
  have hs1 : 1 ≤ (s:ℝ) := by linarith
  have hd : exp (exponent s) ≤ (k:ℝ) := Nat.le_ceil _
  have h : exp (10^32 * (s:ℝ)^54) ≤ (k:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hd 2)
    rw [←exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
    unfold exponent
    linarith only [one_le_pow₀ (n:=53) hs1,one_le_pow₀ (n:=54) hs1]
  have hk : (k:ℝ) ≤ width s k := by
    exact_mod_cast k_le_width (by exact_mod_cast hs1 : 1 ≤ s) k
  have hx : exp ((k:ℝ)^2) ≤ (tests s k:ℝ) := by
    unfold tests
    refine le_trans (exp_le_exp.mpr ?_) (Nat.le_ceil _)
    rw [Nat.cast_pow]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1)))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  have hg := hx.trans (tests_le_gap hs1 k)
  exact (exp_le_exp.mpr h).trans (hg.trans
    (le_self_pow₀ ((one_le_exp (sq_nonneg _)).trans hg) (by decide)))

#print axioms cost_lower
#print axioms cost_upper

end ABCHeight.Digits
