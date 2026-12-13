module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/
public import DigitTransport.Scale

/-!
# Basic bounds for scale parameters
-/

public section
namespace OAI.NumberTheory.ABC.DigitTransport.Scale

variable (σ : Scale)

theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem n_pos : 0 < σ.n := σ.hn

theorem Cstar_pos : 0 < σ.Cstar := by unfold Cstar; have := σ.S_pos; have := σ.W_pos; positivity
theorem rho_pos : 0 < σ.rho := one_div_pos.mpr
  (mul_pos (by norm_num) (lt_min (mul_pos (by norm_num) σ.W_pos) σ.S_pos))
theorem zeta_pos : 0 < σ.zeta := one_div_pos.mpr σ.S_pos
theorem zeta_lt_one : σ.zeta < 1 := (div_lt_one σ.S_pos).mpr σ.S_gt_one
theorem zeta_le_one : σ.zeta ≤ 1 := σ.zeta_lt_one.le

theorem B_pos : 0 < σ.B := mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos σ.S_pos _)) (pow_pos σ.W_pos _)) (packetScale_pos _)
theorem mstar_pos : 0 < σ.mstar := Nat.ceil_pos.mpr (Real.exp_pos _)
theorem N_pos : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)

instance : NeZero σ.n := ⟨σ.n_pos.ne'⟩
instance : NeZero σ.mstar := ⟨σ.mstar_pos.ne'⟩
instance : NeZero σ.N := ⟨σ.N_pos.ne'⟩

theorem separation_gt_one : 1 < σ.separation :=
  lt_add_of_pos_right _ (div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.mstar_pos)) σ.zeta_pos)

theorem separation_pos : 0 < σ.separation := zero_lt_one.trans σ.separation_gt_one

theorem gamma_pos : 0 < σ.gamma := by unfold gamma; have := σ.S_pos; have := σ.W_pos; positivity
theorem a_pos : 0 < σ.a := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos σ.S_pos _))
theorem beta_pos : 0 < σ.beta := by unfold beta; have := σ.S_pos; have := σ.W_pos; positivity
theorem lam_pos : 0 < σ.lam := by unfold lam; have := σ.S_pos; have := σ.W_pos; positivity
theorem kappa_pos : 0 < σ.kappa := by unfold kappa; have := σ.S_pos; have := σ.W_pos; positivity
theorem cmask_pos : 0 < σ.cmask := by unfold cmask; have := σ.S_pos; have := σ.W_pos; positivity

theorem N_gt_one : 1 < σ.N := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos

theorem mstar_gt_one : 1 < σ.mstar := by
  apply Nat.lt_ceil.mpr
  rw [Nat.cast_one, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr σ.n_pos)) σ.B_pos

end OAI.NumberTheory.ABC.DigitTransport.Scale
