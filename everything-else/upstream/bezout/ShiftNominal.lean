module

/- Nominal degree U for the probe, actual degree T for energy and jets. -/

public import ShiftScale
import DigitTransport.Bounds
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace ABCHeight.Shift.Setup

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

variable (C : Setup)

def rate : ℝ := 1 - 4/3*C.ε
def U : ℕ := ⌊C.rate * C.T⌋₊
def d : ℝ := 2*C.τ
def w : ℝ := C.d + ((C.T:ℝ)-C.U)/C.U + C.τ

lemma rate_bounds : 5/6 ≤ C.rate ∧ C.rate ≤ 1 := by
  unfold rate
  constructor <;> linarith only [C.small, C.pos]

lemma nominal : (C.U:ℝ) ≤ C.rate*C.T :=
  Nat.floor_le (mul_nonneg ((by norm_num : (0:ℝ) ≤ 5/6).trans C.rate_bounds.1) C.T_pos.le)

lemma nominal_lower : C.rate*C.T ≤ (C.U:ℝ) + 1 := (Nat.lt_floor_add_one _).le

lemma UT : C.U ≤ C.T := by
  exact_mod_cast C.nominal.trans (mul_le_of_le_one_left C.T_pos.le C.rate_bounds.2)

lemma floor_ratio : 4/5 * C.T ≤ (C.U:ℝ) := by
  have h := mul_le_mul_of_nonneg_right C.rate_bounds.1 C.T_pos.le
  linarith only [h, C.nominal_lower, C.τT', mul_le_mul_of_nonneg_right C.τle C.T_pos.le, C.T_pos]

lemma Upos : (0:ℝ) < C.U := by linarith only [C.floor_ratio, C.T_pos]

lemma dpos : 0 < C.d := mul_pos (by norm_num) C.τpos

lemma dw : C.d ≤ C.w := by
  have h : 0 ≤ ((C.T:ℝ)-C.U)/C.U :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr C.UT)) C.Upos.le
  unfold w
  linarith only [h, C.τpos]

lemma wle : C.w ≤ 1/2 := by
  have h : ((C.T:ℝ)-C.U)/C.U ≤ 1/4 :=
    (div_le_iff₀ C.Upos).mpr (by linarith only [C.floor_ratio])
  unfold w d
  linarith only [h,C.τle]

lemma w_exact : (C.w-C.d)*C.U = (C.T:ℝ)-C.U + C.τ*C.U := by
  unfold w
  rw [add_assoc,add_sub_cancel_left,add_mul,div_mul_cancel₀ _ C.Upos.ne']

lemma JU : C.J ≤ C.U := by
  refine Nat.floor_le_of_le ?_
  linarith only [mul_le_mul_of_nonneg_right C.ρtiny C.T_pos.le,
    mul_le_mul_of_nonneg_right C.τle C.T_pos.le, C.floor_ratio, C.T_pos]

lemma Ujet : 3 * (C.J:ℝ) + 1 ≤ 2*C.τ*C.U := by
  linarith only [C.jet, mul_le_mul_of_nonneg_left C.floor_ratio C.τpos.le,
    mul_pos C.τpos C.T_pos]

lemma Ularge : C.k ^ 2 ≤ C.U := by
  have h : C.X ≤ C.T :=
    ((C.X_le_H.trans (le_self_pow₀ C.one_le_H (by decide : 3 ≠ 0))).trans C.q_lo).trans C.T_lo
  have hk : (2:ℝ) ≤ C.k := ((by norm_num : (2 : ℝ) ≤ 10^10).trans C.s_lo).trans C.s_le_k
  have ht := C.power (by decide : 3 ≤ 10000)
  have he : (C.k:ℝ)^2 ≤ (C.U:ℝ) := by
    linarith only [h, ht, mul_le_mul_of_nonneg_left hk (sq_nonneg (C.k:ℝ)), C.floor_ratio,
      C.T_pos]
  exact_mod_cast he

lemma base_room : C.s * (6:ℝ) ≤ 2*C.d*C.U := by
  unfold d
  linarith only [C.τT, mul_le_mul_of_nonneg_left C.floor_ratio C.τpos.le,
    mul_pos C.τpos C.T_pos]

lemma weight_room : 6 ≤ C.d*C.U := by
  unfold d
  linarith only [C.τT', mul_le_mul_of_nonneg_left C.floor_ratio C.τpos.le]

end ABCHeight.Shift.Setup
