module

public import FilEstimates

/-!
One estimate controls a boundary translation, an elementary conjugation,
and the cost of the recursive words. We separate off the identity term.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real Finset

variable {s : ℕ} {Y U E K K' : ℝ} {x : ℤ} {v w : Vec s}

def bend (x : ℤ) (v : Vec s) : Vec s := shift x v - v

theorem bend_sum (x : ℤ) (v : Vec s) :
    bend x v = ∑ j ∈ range s, Ring.choose x (j+1) • descend (j+1) v := by
  have he : shift x v = ∑ j ∈ range (s+1), Ring.choose x j • descend j v := by
    rw [sum_range_succ, descend_last, smul_zero, add_zero]
    rfl
  rw [bend, he, sum_range_succ', Ring.choose_zero_right, one_smul,
    descend_zero, add_sub_cancel_right]

theorem sum_log_bound {f : ℕ → Vec s} {t : ℝ}
    (i : Fin s) (h : ∀ j < s, |(f j i : ℝ)| ≤ exp t) :
    |((∑ j ∈ range s, f j) i : ℝ)| ≤ exp (t+s) := by
  rw [Finset.sum_apply, Int.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j ∈ range s, exp t := sum_le_sum fun j hj => h j (mem_range.mp hj)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, add_comm, exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (s:ℝ)]) (exp_pos _).le

theorem Size.bend (hv : Size Y K v) (hx : |(x:ℝ)| ≤ exp U) (hu : 0 ≤ U)
    (he : 0 ≤ E) (hb : U ≤ Y+E) :
    Size Y (K + s^2 + s + s*E + U - Y) (Filiform.bend x v) := by
  rw [bend_sum]
  intro i
  rw [show ((i.val:ℝ)+1)*Y + (K + s^2 + s + s*E + U - Y) =
    ((i.val:ℝ)+1)*Y + K + s^2 + s*E + U - Y + s by ring]
  apply sum_log_bound i
  intro j hj
  rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, descend_apply]
  split
  · rename_i h
    rw [abs_mul]
    refine le_trans (mul_le_mul (choose_log hx hu (Nat.succ_le_of_lt hj))
      (hv _) (abs_nonneg _) (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp, Nat.cast_add, Nat.cast_one, Nat.cast_sub h,
      Nat.cast_add, Nat.cast_one]
    have hj' : (j:ℝ)+1 ≤ s := by exact_mod_cast hj
    have hj0 := Nat.cast_nonneg (α:=ℝ) j
    nlinarith only [mul_le_mul_of_nonneg_right hj' (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_right hj' he, mul_le_mul_of_nonneg_right hb hj0, he]
  · simp only [Int.cast_zero,mul_zero,abs_zero]
    exact (exp_pos _).le

theorem Size.shift (hv : Size Y K v) (hx : |(x:ℝ)| ≤ exp U) (hu : 0 ≤ U)
    (he : 0 ≤ E) (hb : U ≤ Y+E) :
    Size Y (K + s^2 + s + (s+1)*E + 1) (Filiform.shift x v) := by
  have hh := hv.bend hx hu he hb
  have hz : Filiform.shift x v = Filiform.bend x v + v := (sub_add_cancel ..).symm
  rw [hz]
  apply Size.add
  · exact hh.mono (by linarith)
  · exact hv.mono (by have := Nat.cast_nonneg (α:=ℝ) s; nlinarith)

theorem Size.move (hv : Size Y K v) (hx : |(x:ℝ)| ≤ exp Y) (hy : 0 ≤ Y) :
    Size Y (K + s^2 + s + 1) (Filiform.shift x v) := by
  simpa only [mul_zero,add_zero] using hv.shift hx hy le_rfl (le_of_eq (add_zero _).symm)

end ABCHeight.Filiform
