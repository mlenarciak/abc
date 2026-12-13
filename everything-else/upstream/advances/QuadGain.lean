module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import QuadBlock
public import SharpScale
import all OAI.NumberTheory.ABC.Rational.ProbesArch
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
Two entries pay for the archimedean cost. Any one detects repeated prime factors.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Quad

variable [WeakSide]

open ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational Probes

variable (C : Setup)

omit [WeakSide] in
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

omit [WeakSide] in
lemma grouping : 1 / (C.param.E : ℝ) ≤ C.τ / 3 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (E_pos C.param))]
  have h : 3 ≤ C.τ * C.param.E := (div_le_iff₀' C.τpos).mp (Nat.le_ceil _)
  linarith only [h]

def block (r : Record C.param C.t) (i : Fin 3) : ℕ :=
  (r.factor i).divisor (charge C.ε i) (nominal C.T C.ε i) C.J

private lemma strong (r : Record C.param C.t) (i : Fin 3) (hi : i ≠ weak) :
    C.T * ((1/2 - 4*C.ε - 3*C.τ) * log (C.t.val i) - log (radical (C.t.val i))) ≤
      log (block C r i) := by
  have h := divisor_bound (δ := charge C.ε i) (r.factor i) C.τpos.le C.jet
    (entry_pos C.t i) (grouping C) (nominal_bound (u:=C.ε) i)
  unfold block
  simp only [nominal, charge, ite_eq_right hi,Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  have hL := Real.log_nonneg (Nat.one_le_cast (α:=ℝ).mpr (entry_pos C.t i))
  have hs : 0 ≤ C.τ*C.T*log (C.t.val i) :=
    mul_nonneg (mul_nonneg C.τpos.le (Nat.cast_nonneg _)) hL
  linear_combination h + hs

private lemma weak_block (r : Record C.param C.t) :
    C.T * ((log (C.t.val weak) - log (radical (C.t.val weak)))/(divisor C.ε) + second (C.t.val weak)/16 - C.ε*log (C.t.val weak) - 3*C.τ*log (C.t.val weak)) ≤
      log (block C r weak) := by
  have h := weak_gain (r.factor weak) C.τpos.le C.jet C.pos.le (entry_pos C.t weak) (grouping C)
  unfold block
  simp only [nominal,charge]
  exact h

def term (i : Fin 3) : ℝ :=
  if i = weak then
    (log (C.t.val i) - log (radical (C.t.val i)))/(divisor C.ε) + second (C.t.val weak)/16 -
      C.ε*log (C.t.val i) - 3*C.τ*log (C.t.val i)
  else
    (1/2 - 4*C.ε - 3*C.τ) * log (C.t.val i) - log (radical (C.t.val i))

private lemma block_bound (r : Record C.param C.t) (i : Fin 3) :
    C.T * term C i ≤ log (block C r i) := by
  unfold term
  split
  · subst i
    exact weak_block C r
  · exact strong C r i ‹i ≠ weak›

def other (t : Triple) (i : Fin 3) : ℕ :=
  if i = 0 then t.b*t.c else if i = 1 then t.a*t.c else t.a*t.b

def deficit : Prop :=
  log (radical (other C.t weak)) + (9*C.ε + 15*C.τ)*C.t.H ≤
    (if weak=0 then recovery C.ε*(C.t.H-log C.t.a) else 0) +
      (log (C.t.val weak) - log (radical (C.t.val weak)))/(divisor C.ε) + second (C.t.val weak)/16

lemma gain (bad : deficit C) :
    (C.t.H + log C.t.a) / 2 + rateLoss C.ε * (C.t.H - log C.t.a) + 5*C.τ*C.t.H ≤
      term C 0 + term C 1 + term C 2 := by
  have hb : log C.t.b ≤ C.t.H := entry_le C.t 1
  have hp := C.pos
  have hτ := C.τpos
  have ha : log C.t.a ≤ C.t.H := entry_le C.t 0
  have hc := C.t.H_pos
  have hbc : Nat.Coprime C.t.b C.t.c :=
    entries_pairwise C.t (by decide : (1:Fin 3) ≠ 2)
  have hac : Nat.Coprime C.t.a C.t.c :=
    entries_pairwise C.t (by decide : (0:Fin 3) ≠ 2)
  have h0 : C.t.val 0 = C.t.a := rfl
  have h1 : C.t.val 1 = C.t.b := rfl
  have h2 : C.t.val 2 = C.t.c := rfl
  have hH : log C.t.c = C.t.H := rfl
  have hh : weak=0 ∨ weak=1 ∨ weak=2 := by omega
  rcases hh with hw|hw|hw <;>
    simp only [deficit,term,rateLoss,other,hw,h0,h1,h2,hH,log_radical_mul hbc,
      log_radical_mul hac,log_radical_mul C.t.cop,↓reduceIte,
      show (0:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 0 by decide, show (0:Fin 3) ≠ 2 by decide,
      show (1:Fin 3) ≠ 2 by decide, show (2:Fin 3) ≠ 1 by decide] at bad ⊢
  · linear_combination bad + (second_large C)/2 + (4*C.ε+3*C.τ)*hb +
      1/2*C.τ*hc.le + (C.ε+3*C.τ)*ha
  · linear_combination bad + (C.ε+3*C.τ)*hb + C.τ*hc.le + (2*C.ε+3*C.τ)*ha
  · linear_combination bad + (second_large C)/2 + (4*C.ε+3*C.τ)*hb +
      1/2*C.τ*hc.le + (2*C.ε+3*C.τ)*ha

theorem good (r : Record C.param C.t) (hw : 2*C.ε ≤ 1/2) (bad : deficit C) :
    GoodProbe (1 / (C.s : ℝ) * (C.T * C.t.H)) (C.T * C.t.H)
      (probe (digitForm r.c) C.ε C.T C.J r.z) := by
  refine ⟨arch_all r C.pos.le hw C.big_step (NeZero.pos _), ?_, ?_⟩
  · refine ⟨block C r, fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow (charge_nonneg C.pos.le i))
        ((r.factor j).divisor_dvd_pow (charge_nonneg C.pos.le j)) ((entries_pairwise C.t h).pow _ _)
    · exact fun ℓ => block_dvd (r.factor ℓ) (digitForm r.c) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (arch_first r C.pos.le hw C.big_step (NeZero.pos _) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le, Fin.sum_univ_three]
      refine le_trans ?_ (add_le_add (add_le_add
        (block_bound C r 0) (block_bound C r 1)) (block_bound C r 2))
      rw [show C.param.eps = C.τ from rfl, show 1 / (C.s:ℝ) = C.τ from rfl]
      linear_combination (C.T:ℝ) * gain C bad
  · intro ℓ h i j k
    rw [probe_apply, probe_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

end ABCHeight.Quad
