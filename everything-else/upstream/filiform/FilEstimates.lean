module

public import FilBoxes

/-!
Quantitative estimates for the integral shift action. A vector at scale Y
and slack K has its coordinate i below exp((i+1)Y+K) in absolute value.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open Real Finset

variable {s : ℕ} {Y U E K K' : ℝ} {x : ℤ} {v w : Vec s}

def Size (Y K : ℝ) (v : Vec s) : Prop :=
  ∀ i, |(v i : ℝ)| ≤ exp (((i.val:ℝ)+1)*Y+K)

theorem Size.mono (hv : Size Y K v) (h : K ≤ K') : Size Y K' v :=
  fun i => (hv i).trans (exp_le_exp.mpr (by gcongr))

theorem Size.zero (s : ℕ) (Y K : ℝ) : Size Y K (0 : Vec s) := by
  intro i
  simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
  exact (exp_pos _).le

theorem Size.neg (hv : Size Y K v) : Size Y K (-v) := by
  intro i
  simpa only [Pi.neg_apply,Int.cast_neg,abs_neg] using hv i

theorem Size.add (hv : Size Y K v) (hw : Size Y K w) : Size Y (K+1) (v+w) := by
  intro i
  rw [Pi.add_apply, Int.cast_add, ← add_assoc, exp_add]
  refine (abs_add_le ..).trans ((add_le_add (hv i) (hw i)).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (1:ℝ)])
    (exp_pos _).le

theorem Size.sub (hv : Size Y K v) (hw : Size Y K w) : Size Y (K+1) (v-w) := by
  rw [sub_eq_add_neg]
  exact hv.add hw.neg

theorem Size.rescale (hv : Size Y K v) (h : U ≤ Y) :
    Size U (K+s*(Y-U)) v := by
  intro i
  refine (hv i).trans (exp_le_exp.mpr ?_)
  have hi : (i.val:ℝ)+1 ≤ s := by exact_mod_cast i.isLt
  nlinarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)]

theorem Size.grow (hv : Size U K v) (h : U ≤ Y) :
    Size Y (K+U-Y) v := by
  intro i
  refine (hv i).trans (exp_le_exp.mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) i.val)]

theorem Size.first [NeZero s] (hx : |(x:ℝ)| ≤ exp K) (Y : ℝ) :
    Size Y (K-Y) (spike (0:Fin s) x) := by
  intro i
  rw [spike]
  split
  · rename_i h
    rw [← h, Fin.val_zero, Nat.cast_zero, zero_add, one_mul, add_sub_cancel]
    exact hx
  · simp only [Int.cast_zero,abs_zero]
    exact (exp_pos _).le

theorem Box.col_size (g : Box s Y) : Size Y 0 g.val.col := by
  intro i
  simpa only [entry, weight, Nat.cast_add, Nat.cast_one, add_zero] using g.inside (some i)

theorem Box.z_size (g : Box s Y) : |(g.val.z : ℝ)| ≤ exp Y := by
  simpa only [entry, weight, Nat.cast_one, one_mul] using g.inside none

theorem choose_recur (z : ℤ) (n : ℕ) :
    ((n:ℤ)+1)*Ring.choose z (n+1) = Ring.choose z n * (z-n) := by
  simpa only [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    show n.succ - n = 1 by omega, Ring.choose_one_right] using
    Ring.choose_smul_choose z (Nat.le_succ n)

theorem choose_log (hx : |(x:ℝ)| ≤ exp U) (hU : 0 ≤ U) {j : ℕ} (hj : j ≤ s) :
    |((Ring.choose x j : ℤ) : ℝ)| ≤ exp (j*(U+s)) := by
  induction j with
  | zero => simp
  | succ n ih =>
    have hk : (n:ℝ) ≤ s := by exact_mod_cast n.le_succ.trans hj
    have hc : ((n:ℝ)+1)* ((Ring.choose x (n+1) : ℤ) : ℝ) =
        ((Ring.choose x n : ℤ) : ℝ)*(x-n) := by exact_mod_cast choose_recur x n
    have hz : |(x:ℝ)-n| ≤ exp (U+s) := by
      rw [exp_add]
      refine (abs_sub ..).trans ?_
      rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)]
      refine (add_le_add hx hk).trans ?_
      have he := one_le_exp hU
      nlinarith [add_one_le_exp (s:ℝ), Nat.cast_nonneg (α:=ℝ) s]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, exp_add]
    refine le_trans ?_ (mul_le_mul (ih (Nat.le_of_succ_le hj)) hz (abs_nonneg _) (exp_pos _).le)
    rw [← abs_mul, ← hc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by simp)

end ABCHeight.Filiform
