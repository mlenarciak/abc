module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import WideForm
public import SharpScale
import all OAI.NumberTheory.ABC.Rational.ProbesArch
import OAI.NumberTheory.ABC.Rational.ProbesBounds
import all OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.ProbesDivisor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Field

/-!
Sharp saving with independent costs for weight and multiplicity.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Sharp

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational Probes

section
variable {P : Param} {t : Triple} {δ : ℝ} (r : Record P t)

private lemma cost_first (hd : 0 ≤ δ) (hu : δ ≤ 1/2) :
    (digitForm r.c).mu δ 0 * step P t ≤
      (t.H + log t.a) / 2 + δ * (t.H - log t.a) + P.eps * t.H := by
  have ha := r.cost_entry 0
  change _ ≤ log t.a + _ at ha
  have hp' : 0 ≤ 1 / 2 - δ := sub_nonneg.mpr hu
  rw [Form.mu, ite_eq_left rfl]
  linear_combination (1 / 2 + δ) * r.cost_global + (1 / 2 - δ) * ha

lemma small_digits (big : P.k ≤ step P t) (i) :
    |(r.z i : ℝ)| ≤ exp (2 * t.H / P.k) := by
  have hs : 1 ≤ step P t := P.one_le_k.trans big
  have he : 2 ≤ exp (step P t) := by linarith only [hs, add_one_le_exp (step P t)]
  refine (r.z_bound i).trans ?_
  rw [mul_div_assoc, ← step, two_mul, exp_add]
  nlinarith only [he]

end

namespace Wide

variable {P : Param} {t : Triple} {δ w : ℝ} (r : Record P t)

private lemma cost (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1/2) (ℓ) :
    (pad (digitForm r.c) w δ).mu δ ℓ * step P t ≤ 2 * (t.H + P.eps * t.H) := by
  refine (mul_le_mul_of_nonneg_right (mu_le _ (hdw.trans hw) ℓ) (step_pos P t).le).trans ?_
  rw [show (pad (digitForm r.c) w δ).K =
      (digitForm r.c).K + extra (digitForm r.c) w δ from rfl, Nat.cast_add, add_mul, two_mul]
  exact add_le_add r.cost_global
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (extra_le _ hd hdw hw))
      (step_pos P t).le).trans r.cost_global)

private lemma pay (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1/2) (big : 100 ≤ P.eps * step P t)
    (ℓ) :
    (step P t + 3) * ((pad (digitForm r.c) w δ).mu δ ℓ + 2) + step P t ≤
      (pad (digitForm r.c) w δ).mu δ ℓ * step P t + 3 * P.eps * t.H := by
  have hp := P.epos
  have h₁ : 3 * step P t ≤ P.eps * t.H := by
    conv_rhs => rw [← k_step P t, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (3 : ℝ) ≤ 100).trans (hundred_le_eps_mul_k P))
      (step_pos P t).le
  have h₂ : 6 ≤ P.eps * t.H :=
    ((by norm_num : (6 : ℝ) ≤ 100).trans (big)).trans
      (mul_le_mul_of_nonneg_left (step_le P t) hp.le)
  have h₃ : 3 * (pad (digitForm r.c) w δ).mu δ ℓ ≤ P.eps * t.H := by
    have hm := (Nat.cast_nonneg _).trans (k_le_mu (pad (digitForm r.c) w δ) hd ℓ)
    have hH := t.H_pos
    linear_combination
      P.eps / 4 * cost r hd hdw hw ℓ +
      (pad (digitForm r.c) w δ).mu δ ℓ / 4 * ((by norm_num : (12 : ℝ) ≤ 100).trans (big)) +
      P.eps * t.H / 2 * ((eps_le_half P).trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
  linear_combination h₁ + h₂ + h₃

lemma arch_all (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1/2) (big : 100 ≤ P.eps * step P t)
    {T J : ℕ} (hT : 0 < T) (ℓ i j) :
    |((pad (digitForm r.c) w δ).S δ T J r.z ℓ i j : ℝ)| ≤ exp (3 * (T * t.H)) := by
  refine (abs_S_le (pad (digitForm r.c) w δ) hd hT (step_pos P t).le r.z_bound _ (norm_g r.c ℓ) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hH := t.H_pos
  have hs := step_pos P t
  linear_combination pay r hd hdw hw big ℓ + cost r hd hdw hw ℓ +
    5 * t.H * (P.ele.trans (by norm_num : (1:ℝ) / 100 ≤ 1 / 5)) + hs.le

lemma arch_first (hd : 0 ≤ δ) (hdw : δ ≤ w) (hw : w ≤ 1/2) (big : 100 ≤ P.eps * step P t)
    {T J : ℕ} (hT : 0 < T) (i j) :
    |((pad (digitForm r.c) w δ).S δ T J r.z 0 i j : ℝ)| ≤
      exp (T * ((t.H + log t.a) / 2 + w * (t.H - log t.a) + 4 * P.eps * t.H)) := by
  refine (abs_S_le (pad (digitForm r.c) w δ) hd hT (step_pos P t).le r.z_bound _ (norm_g r.c 0) i j).trans
    (exp_le_exp.mpr ?_)
  rw [mul_comm (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hs := step_pos P t
  linear_combination pay r hd hdw hw big 0 +
    step P t * (first (digitForm r.c) hd hdw hw).2 + cost_first r (hd.trans hdw) hw

end Wide

section
variable {E T J n : ℕ} {τ δ : ℝ}

private lemma remain_bound (hτ : 0 ≤ τ) (hJ : 3 * (J : ℝ) + 1 ≤ τ * T) (x : Fin E) :
    T * (((1 / 2) - (2 * δ + τ)) * powIdx x - (1 / 2)) ≤ remain δ T J x := by
  have hu : (quota δ T x : ℝ) ≤ (remain δ T J x : ℝ) + 3 * J := by
    exact_mod_cast (by unfold remain quota'; omega :
      quota δ T x ≤ remain δ T J x + 3 * J)
  unfold quota at hu
  linear_combination hu + hJ + τ * T * ((Nat.one_le_cast (α := ℝ)).mpr (powIdx_pos x))
    + (Nat.lt_floor_add_one ((T : ℝ) * (((powIdx x : ℝ) - 1) / 2 - 2 * δ * powIdx x))).le

private lemma divisor_bound (G : Factors E n) (hτ : 0 ≤ τ) (hJ : 3 * (J : ℝ) + 1 ≤ τ * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ τ / 3) :
    T * ((log n - log (radical n)) / 2 - (2 * δ + 7/6 * τ) * log n)
      ≤ log (G.divisor δ T J) := by
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (τ / 3) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hE (Real.log_nonneg (Nat.one_le_cast.mpr hn))))
  calc
    _ ≤ T * ((1 / 2 - (2 * δ + τ)) * log n - 1 / 2 * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) / 2 * hover
    _ = ∑ x, (T * ((1 / 2 - (2 * δ + τ)) * powIdx x - 1 / 2)) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [Factors.divisor, G.log_prod]
      exact Finset.sum_le_sum (fun x _ =>
        mul_le_mul_of_nonneg_right (remain_bound hτ hJ x) (G.log_nonneg x))


/-- Multiplicity one contributes no loss. On all larger exponents e the
inequality e ≤ 2(e−1) charges the loss to the repeated part of a number. -/
private lemma repeated_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (hd : b ≤ 2 * δ + τ)
    (G : Factors E n) (hτ : 0 ≤ τ) (hJ : 3 * (J : ℝ) + 1 ≤ τ * T)
    (hn : 0 < n) (hE : 1 / (E : ℝ) ≤ τ / 3) :
    T * ((log n - log (radical n)) / 2 - (2 * δ + 7/6 * τ) * log n +
      b * max 0 (2 * log (radical n) - log n)) ≤ log (G.divisor δ T J) := by
  by_cases h : 2 * log (radical n) - log n ≤ 0
  · rw [max_eq_left h, mul_zero, add_zero]
    exact divisor_bound G hτ hJ hn hE
  rw [max_eq_right (not_le.mp h).le]
  have h0 : 0 ≤ 1/2 - 2*b := by linarith only [hb']
  have hn' := Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hn)
  have hover : ∑ x, log (G.g x) ≤ log (radical n) + log n * (τ / 3) :=
    G.overhead.trans (by
      rw [div_eq_mul_one_div (log (n : ℝ))]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hn'))
  calc
    _ ≤ T * ((1/2 - (2*δ + τ) - b) * log n - (1/2 - 2*b) * ∑ x, log (G.g x)) := by
      linear_combination (T : ℝ) * (1/2 - 2*b) * hover +
        (2/3) * T * b * log n * hτ
    _ = ∑ x, (T * ((1/2 - (2*δ + τ) - b) * powIdx x - (1/2 - 2*b))) * log (G.g x) := by
      rw [← G.sum_log, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      rw [Factors.divisor, G.log_prod]
      refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right ?_ (G.log_nonneg x))
      by_cases hx : powIdx x = 1
      · rw [hx, Nat.cast_one]
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (by linarith only [hd])) (Nat.cast_nonneg _)
      · have hx' : (2:ℝ) ≤ powIdx x := by
          exact_mod_cast (by have := powIdx_pos x; omega : 2 ≤ powIdx x)
        linear_combination remain_bound (δ := δ) hτ hJ x + T * b * hx'

/-- The nonnegative lower bound on log mass carried by valuation-one factors. -/
def firstMass (n : ℕ) : ℝ := max 0 (2 * log (radical n) - log n)

def excess (t : Triple) : ℝ := ∑ ℓ, firstMass (t.val ℓ)

lemma excess_nonneg (t : Triple) : 0 ≤ excess t :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

end

namespace Setup
variable (C : Setup)

lemma second_large : C.t.H ≤ log C.t.b + C.τ * C.t.H := by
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

def w : ℝ := 501/1000 * C.ε + 2 * C.τ
def d : ℝ := 109/400 * C.ε + 2 * C.τ

lemma dpos : 0 < C.d := by
  unfold d
  linarith only [C.pos, C.τpos]

lemma dw : C.d ≤ C.w := by
  unfold d w
  linarith only [C.pos]

lemma wle : C.w ≤ 1 / 2 := by
  unfold w
  linarith only [C.small, C.τle]

def wideDeficit : Prop :=
  C.ε ≤ 1 / 8 ∧
  C.t.R ≤ (1 - (1591/500 * C.ε + 2 / C.s + 40 * C.τ)) * C.t.H - 11/125 * C.ε * log C.t.a +
    109/100 * C.ε * excess C.t

lemma wideGain (bad : C.wideDeficit) :
    (C.t.H + log C.t.a) / 2 + C.w * (C.t.H - log C.t.a) + 4 * C.τ * C.t.H +
      1 / C.s * C.t.H ≤
      ((∑ ℓ, log (C.t.val ℓ)) - C.t.R) / 2 -
      (2 * C.d + 7/6 * C.τ) * ∑ ℓ, log (C.t.val ℓ) + 109/200 * C.ε * excess C.t := by
  rw [Fin.sum_univ_three]
  change _ ≤ (log C.t.a + log C.t.b + C.t.H - C.t.R) / 2 -
      (2 * C.d + 7/6 * C.τ) * (log C.t.a + log C.t.b + C.t.H) + 109/200 * C.ε * excess C.t
  have ha : log C.t.a ≤ C.t.H := entry_le C.t 0
  have hb : log C.t.b ≤ C.t.H := entry_le C.t 1
  have hp := C.pos
  have hτ := C.τpos
  obtain ⟨_, bad⟩ := bad
  unfold w d
  linear_combination bad / 2 + C.second_large / 2 +
    (109/200 * C.ε + 31/6 * C.τ) * hb + (19/6 * C.τ) * ha

theorem wideGood (r : Record C.param C.t) (bad : C.wideDeficit) :
    GoodProbe (1 / (C.s : ℝ) * (C.T * C.t.H)) (C.T * C.t.H)
      ((Wide.pad (digitForm r.c) C.w C.d).S C.d C.T C.J r.z) := by
  refine ⟨Wide.arch_all r C.dpos.le C.dw C.wle C.big_step (NeZero.pos _) , ?_, ?_⟩
  · refine ⟨fun ℓ => (r.factor ℓ).divisor C.d C.T C.J,
      fun ℓ => (r.factor ℓ).divisor_pos, ?_, ?_, ?_⟩
    · intro i j h
      exact Nat.Coprime.of_dvd ((r.factor i).divisor_dvd_pow C.dpos.le)
        ((r.factor j).divisor_dvd_pow C.dpos.le) ((entries_pairwise C.t h).pow _ _)
    · exact fun ℓ => (r.factor ℓ).divisor_dvd_probe (Wide.pad (digitForm r.c) C.w C.d) r.z ℓ (r.eval_g ℓ)
    · intro i j
      apply (Wide.arch_first r C.dpos.le C.dw C.wle C.big_step (NeZero.pos _) i j).trans
      rw [exp_le_exp, le_sub_iff_add_le]
      have hb : 0 ≤ 109/200 * C.ε := by linarith only [C.pos]
      have hb' : 109/200 * C.ε ≤ 1 / 4 := by linarith only [bad.1]
      have hd : 109/200 * C.ε ≤ 2 * C.d + C.τ := by unfold d; linarith only [C.τpos]
      apply le_trans _ (Finset.sum_le_sum (fun ℓ _ => repeated_bound hb hb' hd
        (r.factor ℓ) C.τpos.le C.jet (entry_pos C.t ℓ) C.grouping))
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, sum_log_rad, ← Finset.mul_sum, ← Finset.mul_sum,
        show C.param.eps = C.τ from rfl]
      have hg := C.wideGain bad
      unfold excess firstMass at hg
      linear_combination (C.T : ℝ) * hg
  · -- Disjoint row blocks
    intro ℓ h i j k
    rw [Form.S_apply, Form.S_apply]
    split
    · next hi => rw [ite_eq_right (hi.symm ▸ Ne.symm h), mul_zero]
    · rw [zero_mul]

end Setup
end ABCHeight.Sharp
