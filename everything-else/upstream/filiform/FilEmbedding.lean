module

public import FilDifference

/-!
The moment-basis lift of the integral mask group into UT.
A single integer multiplier is allowed on the vector coordinate.
-/

@[expose] public section
noncomputable section
namespace ABCHeight.Filiform
open OAI.NumberTheory.ABC.Decoder

variable {s : ℕ} [NeZero s]

/-- Difference columns are the images of the coordinate vectors. -/
def moment (s : ℕ) [NeZero s] : Vec s →+ Vec s where
  toFun v := ∑ i : Fin s, v i • basis s i.val
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem moment_apply (v : Vec s) : moment s v = ∑ i : Fin s, v i • basis s i.val := rfl

theorem moment_spike (i : Fin s) (x : ℤ) :
    moment s (spike i x) = x • basis s i.val := by
  rw [moment_apply, Finset.sum_eq_single i]
  · simp [spike]
  · intro j _ hj
    rw [spike, ite_eq_right (Ne.symm hj), zero_smul]
  · simp

theorem moment_down (v : Vec s) : moment s (down s v) = delta s (moment s v) := by
  rw [moment_apply, moment_apply, map_sum]
  cases s with
  | zero => simp
  | succ s =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc
      (f := fun i : Fin (s+1) => delta (s+1) (v i • basis (s+1) i.val))]
    simp only [down_apply, Fin.val_zero, ite_true, zero_smul, zero_add,
      Fin.val_succ, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      Fin.val_last, Fin.val_castSucc, map_zsmul, ← basis_succ, basis_nil,
      smul_zero, add_zero]
    rfl

theorem moment_shift (z : ℤ) (v : Vec s) :
    moment s (shift z v) = act z (moment s v) := by
  have he (t : ℤ) :
      moment s (shift (t+1) v) = act 1 (moment s (shift t v)) := by
    rw [shift_succ, map_add, moment_down, delta, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, add_sub_cancel]
  induction z using Int.induction_on with
  | zero => rw [shift_zero, act_zero]
  | succ n ih => rw [he, ih, add_comm, act_add]
  | pred n ih =>
    have inj : Function.Injective (act (s:=s) 1) := by
      intro x y h
      have hh := congrArg (act (s:=s) (-1)) h
      rwa [← act_add, ← act_add, neg_add_cancel, act_zero, act_zero] at hh
    apply inj
    rw [← he, sub_add_cancel, ih, ← act_add, add_sub_cancel]

/-- The factor d will be an inverse of (s−1)! modulo p^s. -/
def lift (s : ℕ) [NeZero s] (d : ℤ) : Mask s →* G s ℤ where
  toFun g := column (d • moment s g.col) * D s g.z
  map_one' := by simp
  map_mul' x y := by
    simp only [col_mul, z_mul, map_add, moment_shift, smul_add, column_add, D_add]
    rw [mul_assoc (column _) (D s x.z), ← mul_assoc (D s x.z), D_column,
      map_zsmul, mul_assoc (column _), mul_assoc (column _)]

theorem lift_apply (d : ℤ) (x : Mask s) : lift s d x = column (d • moment s x.col) * D s x.z :=
  rfl

theorem column_top (x : ℤ) : column (spike (top s) x) = central s x := by
  apply entry_ext
  intro r
  rw [entry_column, entry_central, spike]
  by_cases hr : r.j.val = s
  · rw [ite_eq_left hr]
    have he : top s = rowOf r ↔ Root.top s = r := by
      constructor
      · intro h
        have hi : s-1 = s-1-r.i.val := congrArg Fin.val h
        apply Root.ext <;> apply Fin.ext
        · change 0 = r.i.val
          have := r.lt
          omega
        · exact hr.symm
      · rintro rfl
        apply Fin.ext
        simp [top]
    exact if_congr he rfl rfl
  · have hh : Root.top s ≠ r := by rintro rfl; exact hr rfl
    rw [ite_eq_right hr, ite_eq_right hh]

omit [NeZero s] in
theorem spike_smul (j : Fin s) (d x : ℤ) :
    d • spike j x = spike j (d*x) := by
  funext i
  simp only [Pi.smul_apply, spike, zsmul_eq_mul]
  split <;> simp

theorem lift_center (d y : ℤ) :
    lift s d (center s y) = central s ((d * (s-1).factorial) * y) := by
  rw [lift_apply]
  change column (d • moment s (spike (top s) y)) * D s 0 = _
  rw [moment_spike, show (top s).val = s-1 from rfl, basis_top, spike_smul, spike_smul,
    column_top, D_zero, mul_one]
  congr 1
  ring

end ABCHeight.Filiform
