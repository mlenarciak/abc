module

/- Adapted from OpenAI's openai/math, revision 0a7d702, under Apache-2.0.
   The parameter choices and proofs of the tighter estimates are local.
   No changes are required to the cited modules. -/

public import DigitTransport.Params
public import OAI.NumberTheory.ABC.Effective.Rational.Replacement
public import OAI.NumberTheory.ABC.Rational.ProbesRecord
import DigitTransport.Bounds
import Mathlib.Tactic.LinearCombination

/-!
Digit encoding uses its own rational Param and a larger grouping cutoff.
Its auxiliary scale is charged to the existing bound exp(s^19) ≤ k.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Shift

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport

open Real ABC.Rational Probes ABC.Effective.Rational

structure Setup extends Params where
  t : Triple
  ε : ℝ
  pos : 0 < ε
  small : ε ≤ 1 / 8
  target : H = t.H

namespace Setup
variable (C : Setup)

def accuracy : ℝ := min (115*C.W) (C.s:ℝ)

lemma accuracy_lo : 100 ≤ C.accuracy :=
  le_min (C.W_lo.trans (le_mul_of_one_le_left C.W_pos.le (by norm_num)))
    ((by norm_num : (100:ℝ) ≤ 10^10).trans C.s_lo)

lemma accuracy_hi : C.accuracy ≤ (C.s:ℝ) := min_le_right ..
lemma one_le_accuracy : 1 ≤ C.accuracy := (by norm_num : (1:ℝ) ≤ 100).trans C.accuracy_lo
lemma accuracy_pos : 0 < C.accuracy := zero_lt_one.trans_le C.one_le_accuracy

def τ : ℝ := 1 / C.accuracy
def ρ : ℝ := 1 / (4*C.accuracy)
def J : ℕ := ⌊C.ρ * C.T⌋₊

lemma τpos : 0 < C.τ := one_div_pos.mpr C.accuracy_pos
lemma ρpos : 0 < C.ρ := one_div_pos.mpr (mul_pos (by norm_num) C.accuracy_pos)
lemma τle : C.τ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) C.accuracy_lo
lemma ρle : C.ρ ≤ 1 := (one_div_le_one_div_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le (by norm_num) C.one_le_accuracy)).trans (by norm_num)

lemma s3 : 3 ≤ C.s := by
  exact_mod_cast ((by norm_num : (3 : ℝ) ≤ 10^10).trans C.s_lo)

def encodingScale : ℕ := ⌈exp (40 * (C.s : ℝ)^2)⌉₊

lemma encoding_lb : 40 ≤ C.τ * log C.encodingScale := by
  have hh : exp (40 * (C.s : ℝ)^2) ≤ C.encodingScale := Nat.le_ceil _
  rw [τ, one_div, inv_mul_eq_div, le_div_iff₀ C.accuracy_pos]
  refine le_trans ?_ ((le_log_iff_exp_le ((exp_pos _).trans_le hh)).mpr hh)
  exact mul_le_mul_of_nonneg_left (C.accuracy_hi.trans (le_self_pow₀ C.one_le_s (by decide))) (by norm_num)

lemma digits_lower : exp (410 * (C.s : ℝ)^2) ≤ C.k := by
  refine (exp_le_exp.mpr ?_).trans C.k_base
  refine le_trans ?_ (pow_le_pow_right₀ C.one_le_s (by decide : 3 ≤ 19))
  rw [pow_succ' (C.s : ℝ) 2]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (410 : ℝ) ≤ 10^10).trans C.s_lo)
    (sq_nonneg _)

lemma encoding_ub : (C.encodingScale : ℝ)^10 ≤ C.k := by
  have h : (C.encodingScale : ℝ) ≤ exp (40 * (C.s : ℝ)^2 + 1) := by
    refine (Nat.ceil_lt_add_one (exp_pos (40 * (C.s : ℝ)^2)).le).le.trans ?_
    rw [exp_add]
    have he : 1 ≤ exp (40 * (C.s : ℝ)^2) := one_le_exp (by positivity)
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    exact (by linarith only [he] :
      exp (40 * (C.s : ℝ)^2) + 1 ≤ exp (40 * (C.s : ℝ)^2) * 2).trans
        (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
  refine (pow_le_pow_left₀ (by positivity) h 10).trans (le_trans ?_ C.digits_lower)
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_ofNat]
  linarith only [one_le_pow₀ (n := 2) C.one_le_s]

/-- An encoding parameter independent of the Witt length used for certificates. -/
def param : Param where
  eps := C.τ
  s := C.encodingScale
  k := C.k
  epos := C.τpos
  ele := C.τle
  sbig := C.encoding_lb
  klim := C.encoding_ub

lemma power {j : ℕ} (hj : j ≤ 10000) : (C.k : ℝ) ^ j ≤ C.X :=
  (pow_le_pow_right₀ C.one_le_k hj).trans C.k_pow_le

lemma X_big : 101 ≤ C.X :=
  ((by norm_num : (101 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans
    (C.s_le_k.trans C.k_le_X)

lemma digit_square_le_degree : C.k ^ 2 ≤ C.T := by
  have h : C.X ≤ C.T :=
    ((C.X_le_H.trans (le_self_pow₀ C.one_le_H (by decide : 3 ≠ 0))).trans C.q_lo).trans C.T_lo
  exact_mod_cast (C.power (by decide : 2 ≤ 10000)).trans h

lemma length_bound_le_degree : C.s ^ 6 + 2 ≤ C.T := by
  refine le_trans ?_ C.digit_square_le_degree
  have h : C.s ^ 6 ≤ C.k := by
    exact_mod_cast (pow_le_pow_right₀ C.one_le_s (by decide : 6 ≤ 19)).trans C.s_pow
  have k2 : 2 ≤ C.k := by
    exact_mod_cast ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans C.s_lo).trans C.s_le_k
  exact (add_le_add h k2).trans (by rw [← two_mul, sq]; exact Nat.mul_le_mul_right _ k2)

/-- For the counts of rows and columns. -/
lemma log_dimension_bound {n : ℕ} (hn : 0 < n)
    (h : n ≤ C.T ^ (C.k ^ 5)) : log n ≤ C.X ^ 5 := by
  have est : log C.T ≤ C.X ^ 2 := by
    refine (log_le_log C.T_pos C.T_hi).trans ?_
    rw [log_pow, Nat.cast_ofNat, sq]
    exact mul_le_mul_of_nonneg (by linarith only [C.X_big]) C.log_H (by norm_num) C.X_pos.le
  refine (log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_pow, log_pow, Nat.cast_pow]
  refine le_trans ?_ (pow_le_pow_right₀ C.one_le_X (by decide : 3 ≤ 5))
  rw [pow_succ' C.X 2]
  exact mul_le_mul_of_nonneg (C.power (by decide)) est (by positivity) (sq_nonneg _)

lemma fourρ : 4*C.ρ = C.τ := by
  have := C.accuracy_pos
  unfold ρ τ
  field_simp

lemma ρtiny : 4*C.ρ ≤ C.τ := C.fourρ.le

lemma τT : 6 * (C.s : ℝ) ≤ C.τ * C.T := by
  rw [τ, one_div_mul_eq_div, le_div_iff₀ C.accuracy_pos]
  refine le_trans (mul_le_mul_of_nonneg_left C.accuracy_hi (by positivity)) ?_
  have h : (C.s : ℝ)^6 ≤ C.T := by
    exact_mod_cast ((Nat.le_add_right (C.s ^ 6) 2).trans C.length_bound_le_degree)
  refine le_trans ?_ h
  calc
    _ ≤ (C.s : ℝ) * C.s * (C.s : ℝ) := by
      gcongr
      exact (by norm_num : (6 : ℝ) ≤ 10^10).trans C.s_lo
    _ = (C.s : ℝ)^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ C.one_le_s (by decide)

lemma τT' : 6 ≤ C.τ * C.T :=
  (le_mul_of_one_le_right (by norm_num) C.one_le_s).trans C.τT

lemma jet : 3 * (C.J : ℝ) + 1 ≤ C.τ * C.T := by
  have hj : (C.J : ℝ) ≤ C.ρ * C.T := Nat.floor_le (mul_nonneg C.ρpos.le C.T_pos.le)
  linarith only [hj, C.τT', mul_le_mul_of_nonneg_right C.ρtiny C.T_pos.le]

lemma encode_step : C.k ≤ step C.param C.t := by
  apply (le_div_iff₀ C.k_pos).mpr
  rw [← sq, ← C.target]
  exact (C.power (by decide)).trans C.X_le_H

lemma big_step : 100 ≤ C.τ * step C.param C.t :=
  (hundred_le_eps_mul_k C.param).trans
    (mul_le_mul_of_nonneg_left C.encode_step C.τpos.le)

lemma τH : 100 ≤ C.τ * C.t.H :=
  C.big_step.trans (mul_le_mul_of_nonneg_left (step_le C.param C.t) C.τpos.le)

private lemma modulus_bound (ℓ : C.primes) :
    ((ℓ.val ^ C.s : ℕ) : ℝ) ≤ exp (C.X ^ 4 - 1) := by
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (C.prime_hi ℓ) _).trans ?_
  apply (log_le_iff_le_exp (pow_pos (pow_pos C.H_pos _) _)).mp
  rw [log_pow, log_pow, Nat.cast_ofNat]
  have step := mul_le_mul_of_nonneg
    ((by norm_num : (100 : ℝ) ≤ 101).trans C.X_big) C.log_H (by norm_num) C.X_pos.le
  have x2 : 2 ≤ C.X := by linarith only [C.X_big]
  calc
    _ ≤ C.X * (C.X * C.X) :=
      mul_le_mul_of_nonneg (C.s_le_k.trans C.k_le_X) step (Nat.cast_nonneg _)
        (mul_nonneg C.X_pos.le C.X_pos.le)
    _ ≤ _ := by
      rw [pow_succ C.X 3]
      linarith only [one_le_pow₀ (n := 3) C.one_le_X,
        mul_le_mul_of_nonneg_left x2 (pow_nonneg C.X_pos.le 3)]

/-- Build labels indexed as in the criterion; none indexes the target. -/
lemma labels (r : Record C.param C.t) :
    ∃ z : C.Label → C.param.Axis → ℤ, z none = r.z ∧
      (∀ i, IsLabel (digitForm r.c) (z i)) ∧
      (∀ ℓ : C.primes, ∀ j, (z (some ℓ) j : ZMod (ℓ.val ^ C.s)) = z none j) ∧
      ∀ ℓ : C.primes, ∀ j, |(z (some ℓ) j : ℝ)| ≤ exp (C.X ^ 5) := by
  have hm (ℓ : C.primes) : 1 < ℓ.val ^ C.s :=
    one_lt_pow₀ (C.prime ℓ).one_lt (NeZero.ne _)
  choose y label cong cost using fun ℓ : C.primes =>
    replace_label r (hm ℓ) (one_le_pow₀ C.one_le_X) (C.modulus_bound ℓ)
  refine ⟨fun i => i.elim r.z y, rfl, ?_, cong, ?_⟩
  · rintro (_ | ℓ)
    · exact target_label r
    · exact label ℓ
  · intro ℓ j
    refine (cost ℓ j).trans (exp_le_exp.mpr ?_)
    rw [pow_succ' C.X 4]
    exact mul_le_mul_of_nonneg_right (C.power (by decide)) (pow_nonneg C.X_pos.le _)

lemma jet_lower : C.T ≤ C.k * (C.J + 1) := by
  have h := (Nat.lt_floor_add_one (C.ρ * C.T)).le
  have hh : 1 / (C.s : ℝ)^2 ≤ C.ρ := by
    unfold ρ
    rw [sq]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) C.accuracy_pos)
      (mul_le_mul ((by norm_num : (4:ℝ) ≤ 10^10).trans C.s_lo) C.accuracy_hi C.accuracy_pos.le C.s_pos.le)
  replace h := (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg C.T)).trans h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' (pow_pos C.s_pos _)] at h
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  exact h.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ C.one_le_s (by decide : 2 ≤ 19)).trans C.s_pow) (by positivity))

lemma jet_upper : C.J ≤ C.T :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) C.ρle)

end Setup
end ABCHeight.Shift
