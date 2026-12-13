module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import AsymDivisor
public import SharpScale
import all OAI.NumberTheory.ABC.Rational.ProbesArch
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
The first two entries pay for the archimedean cost. The last detects repeated prime factors.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Asym

open ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational Probes

variable (C : Setup)

private lemma second_large : C.t.H ≤ log C.t.b + C.τ * C.t.H := by
  calc
    _ ≤ log (C.t.b * 2) := by
      have hab : C.t.c ≤ C.t.b * 2 := by rw [← C.t.add, mul_two]; gcongr; exact C.t.ab
      exact log_le_log (Nat.cast_pos.mpr C.t.cpos) (by exact_mod_cast hab)
    _ = log C.t.b + log 2 := log_mul (Nat.cast_ne_zero.mpr C.t.bpos.ne') (by norm_num)
    _ ≤ _ := by
      have h := C.τH
      exact add_le_add le_rfl
        ((log_le_self (by norm_num : (0 : ℝ) ≤ 2)).trans ((by norm_num : (2 : ℝ) ≤ 100).trans h))

lemma grouping : 1 / (C.param.E : ℝ) ≤ C.τ / 3 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos C.param))]
  have h : 3 ≤ C.τ * C.param.E := (div_le_iff₀' C.τpos).mp (Nat.le_ceil _)
  linarith only [h]

def block (r : Record C.param C.t) (i : Fin 3) : ℕ :=
  (r.factor i).divisor (charge C.ε i) (nominal C.T i) C.J

private lemma first_two (r : Record C.param C.t) (i : Fin 3) (hi : i ≠ 2) :
    C.T * ((1/2 - 4*C.ε - 2*C.τ) * log (C.t.val i) - log (radical (C.t.val i))) ≤
      log (block C r i) := by
  have h := divisor_bound (δ := charge C.ε i) (r.factor i) C.τpos.le C.jet
    (entry_pos C.t i) (grouping C) (nominal_bound i)
  unfold block
  simp only [nominal, charge, ite_eq_right hi, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
  linear_combination h

private lemma last_block (r : Record C.param C.t) :
    C.T * ((C.t.H - log (radical C.t.c))/32 - C.ε*C.t.H - 3*C.τ*C.t.H) ≤
      log (block C r 2) := by
  apply le_trans _ (divisor_bound (δ := charge C.ε 2) (r.factor 2) C.τpos.le C.jet
    (entry_pos C.t 2) (grouping C) (nominal_bound 2))
  have hl : (C.T:ℝ) ≤ 16*(nominal C.T 2:ℝ) + 15 := by
    exact_mod_cast (by simp [nominal]; omega : C.T ≤ 16 * nominal C.T 2 + 15)
  have hu : 16*(nominal C.T 2:ℝ) ≤ (C.T:ℝ) := by
    exact_mod_cast (by simp [nominal]; omega : 16 * nominal C.T 2 ≤ C.T)
  have hH := C.t.H_pos
  have hp := C.pos
  have hr := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr (radical_pos C.t.c))
  rw [show charge C.ε 2 = 8*C.ε from rfl, show C.t.val 2 = C.t.c from rfl]
  change _ ≤ (nominal C.T 2:ℝ) * ((C.t.H - log (radical C.t.c))/2 - 2*(8*C.ε)*C.t.H) -
    2*C.τ*C.T*C.t.H
  have hh : 15/32 ≤ C.τ*C.T := (by norm_num : (15:ℝ)/32 ≤ 6).trans C.τT'
  linear_combination C.t.H/32 * hl + (log (radical C.t.c)/32 + C.ε*C.t.H) * hu +
    C.t.H * hh

def deficit : Prop :=
  log (radical C.t.c) + 32 * log (radical (C.t.a * C.t.b)) +
    (224*C.ε + 336*C.τ)*C.t.H + (64*C.ε + 64*C.τ)*log C.t.a ≤ C.t.H

lemma gain (bad : deficit C) :
    (C.t.H + log C.t.a) / 2 + 2*C.ε * (C.t.H - log C.t.a) + 5*C.τ*C.t.H ≤
      ((1/2-4*C.ε-2*C.τ)*log C.t.a - log (radical C.t.a)) +
      ((1/2-4*C.ε-2*C.τ)*log C.t.b - log (radical C.t.b)) +
      ((C.t.H - log (radical C.t.c))/32 - C.ε*C.t.H - 3*C.τ*C.t.H) := by
  have hb : log C.t.b ≤ C.t.H := entry_le C.t 1
  have hp := C.pos
  have hτ := C.τpos
  unfold deficit at bad
  rw [log_radical_mul C.t.cop] at bad
  linear_combination bad/32 + (second_large C)/2 + (4*C.ε + 2*C.τ)*hb

lemma charge_nonneg (i) : 0 ≤ charge C.ε i := by
  have := C.pos
  unfold charge
  split <;> positivity

theorem good (r : Record C.param C.t) (hw : 2*C.ε ≤ 1/2) (bad : deficit C) :
    GoodProbe (1 / (C.s : ℝ) * (C.T * C.t.H)) (C.T * C.t.H)
      (probe (digitForm r.c) C.ε C.T C.J r.z) := by
  refine ⟨arch_all r C.pos.le hw C.big_step (NeZero.pos _), ?_, ?_⟩
  · refine ⟨block C r, fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow (charge_nonneg C i))
        ((r.factor j).divisor_dvd_pow (charge_nonneg C j)) ((entries_pairwise C.t h).pow _ _)
    · exact fun ℓ => block_dvd (r.factor ℓ) (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (arch_first r C.pos.le hw C.big_step (NeZero.pos _) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le, Fin.sum_univ_three]
      refine le_trans ?_ (add_le_add (add_le_add
        (first_two C r 0 (by decide)) (first_two C r 1 (by decide))) (last_block C r))
      rw [show C.t.val 0 = C.t.a from rfl, show C.t.val 1 = C.t.b from rfl,
        show C.param.eps = C.τ from rfl]
      have hd : 1 / (C.s:ℝ) ≤ C.τ := one_div_le_one_div_of_le C.W_pos C.W_hi
      have hh := C.t.H_pos
      linear_combination (C.T:ℝ) * gain C bad + ((C.T:ℝ)*C.t.H)*hd
  · intro ℓ h i j k
    rw [probe_apply, probe_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

end ABCHeight.Asym
