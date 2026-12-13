module

/- Lower bounds inside the revised effective ABC proof.
   These use the actual separation, tallness and polarization interfaces.
   They make no assumption on the auxiliary prime interval. -/

public import DigitTransport.Cost.MarkedSpec
public import DigitTransport.ScaleLogs
public import OAI.NumberTheory.ABC.Polar.Moments
public import OAI.NumberTheory.ABC.Rational.ProbesRecord
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

namespace ABCHeight.Barriers

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.DigitTransport Real
open Fintype (card)

variable (σ : DigitTransport.Scale)

private lemma mark_pos : 0 < (σ.mstar : ℝ) := Nat.cast_pos.mpr σ.mstar_pos

private lemma sep : 64 * σ.S * (σ.mstar : ℝ) < σ.separation := by
  rw [Scale.separation, Scale.zeta, one_div, div_inv_eq_mul]
  linarith

/-- Keeping the replacement power X^995 forces this lower bound on log X.
There is no lower bound on X among the hypotheses. -/
public theorem fixed_height {T X : ℝ} (hT : 0 < T) (hX : 0 < X)
    (gap : σ.separation * (T * X^995) ≤ T * X^1000) :
    8 * (σ.n:ℝ) * σ.B + log (64 * σ.S) / 5 < log X := by
  have sm := σ.S_pos
  have mm := mark_pos σ
  have h : σ.separation ≤ X^5 := by
    apply le_of_mul_le_mul_right _ (mul_pos hT (pow_pos hX 995))
    refine gap.trans_eq ?_
    rw [show (1000:ℕ) = 5 + 995 from rfl, pow_add, mul_left_comm]
  have z := log_lt_log (by positivity) ((sep σ).trans_le h)
  rw [log_mul (by positivity) mm.ne', log_pow, Nat.cast_ofNat] at z
  linarith only [z, σ.le_log_mstar]

private lemma price : 8 * σ.S * (σ.mstar:ℝ) ≤ DigitTransport.Cost.threshold σ := by
  have S := σ.S_pos
  have m := mark_pos σ
  have hN := Real.log_natCast_nonneg σ.N
  have hs := log_nonneg σ.one_le_S
  have cp := σ.cmask_pos
  have bp := σ.B_pos
  have it : 1 ≤ DigitTransport.Cost.intercept σ + 2 * σ.n := by
    unfold DigitTransport.Cost.intercept
    linarith only [σ.one_le_nB,hN,hs,
      show 0 ≤ (σ.n:ℝ) * (σ.cmask * σ.B) by positivity, Nat.cast_nonneg (α:=ℝ) σ.n]
  rw [DigitTransport.Cost.threshold,Scale.zeta,one_div, div_inv_eq_mul]
  rw [mul_right_comm 8]
  apply mul_le_mul_of_nonneg_right _ S.le
  linarith only [le_mul_of_one_le_right m.le it, log_natCast_nonneg σ.mstar]

/-- At a winning target with a previous label, the two distinct appearances
of mstar in the interface multiply. This estimate ignores all prime cutoffs. -/
public theorem target_height {K : Type} [Field K] [NumberField K]
    (d : DigitTransport.Cost.Data K σ) (i j : Fin σ.N) (lt : j < i)
    (tall : d.Tall (DigitTransport.Cost.threshold σ)) (wins : d.Wins i) :
    512 * σ.S^2 * (σ.mstar:ℝ)^2 < d.h i := by
  have sp := σ.S_pos
  have mp := mark_pos σ
  have z : 8 * σ.S * (σ.mstar:ℝ) ≤ d.h j := by
    refine le_trans (price σ) (le_trans ?_ (tall j))
    apply le_mul_of_one_le_right (le_trans (by positivity) (price σ))
    linarith only [log_natCast_nonneg (card d.Row), log_natCast_nonneg (card d.Col),
      log_natCast_nonneg (card d.D)]
  calc
    _ = 64 * σ.S * (σ.mstar:ℝ) * (8 * σ.S * (σ.mstar:ℝ)) := by ring
    _ ≤ 64 * σ.S * (σ.mstar:ℝ) * d.h j := mul_le_mul_of_nonneg_left z (by positivity)
    _ < σ.separation * d.h j := mul_lt_mul_of_pos_right (sep σ) (d.h_pos _)
    _ ≤ _ := wins.sep j lt

/-- Even arbitrary replacement heights do not eliminate the exponential if
the target itself is bounded by H^6. -/
public theorem variable_height {K : Type} [Field K] [NumberField K]
    (d : DigitTransport.Cost.Data K σ) (i j : Fin σ.N) (lt : j < i)
    (tall : d.Tall (DigitTransport.Cost.threshold σ)) (wins : d.Wins i)
    {H : ℝ} (_hH : 0 < H) (cap : d.h i ≤ H^6) :
    40 * (σ.n:ℝ) * σ.B < 3 * log H := by
  have mp := mark_pos σ
  have h : (σ.mstar:ℝ)^2 < H^6 := by
    refine lt_of_le_of_lt ?_ ((target_height σ d i j lt tall wins).trans_le cap)
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ σ.one_le_S))
  have z := log_lt_log (by positivity) h
  rw [log_pow, log_pow, Nat.cast_ofNat,Nat.cast_ofNat] at z
  linarith only [z, σ.le_log_mstar]

/-- A single row already forces a quadratic number of channels. -/
public theorem sign_fourth {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
    {A : I → J → ℤ} (sign : ∀ i j, |A i j| = 1) (mom : Polar.Moments A) :
    (card J:ℝ)^2 ≤ 3 * card I := by
  classical
  by_cases z : card J = 0
  · rw [z, Nat.cast_zero,zero_pow (by decide)]
    positivity
  let i := Classical.arbitrary I
  let v : J → ℝ := fun j => A i j
  have sq (j : J) : v j ^ 2 = 1 := by
    have h : |v j| = 1 := by unfold v; exact_mod_cast sign i j
    rw [← sq_abs, h, one_pow]
  have vs : ∑ j, v j ^ 2 = (card J:ℝ) := by
    simp [sq]
  have dot : ∑ j, (A i j : ℝ) * v j = (card J:ℝ) := by
    simpa only [v,pow_two] using vs
  have h := le_trans (Finset.single_le_sum (f := fun a => (∑ j, (A a j : ℝ) * v j)^4)
    (fun a _ => by positivity) (Finset.mem_univ i)) (mom.fourth v)
  rw [vs,dot,show (card J:ℝ)^4 = (card J:ℝ)^2 * (card J:ℝ)^2 by ring] at h
  have hp : 0 < (card J:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  exact le_of_mul_le_mul_right h (pow_pos hp _)

/-- The existing triple encoder has an axis for every digit of every group. -/
public theorem axis_bound (P : Rational.Param) :
    P.k ≤ card P.Axis := by
  have ep := Rational.Probes.E_pos P
  simp only [Rational.Param.Axis, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have h : P.k + 1 ≤ P.E * (P.k + 1) := Nat.le_mul_of_pos_left _ ep
  omega

/-- An obstruction with no assumption that the channel count equals a fixed power of k.
Retaining the original digit axis and sign moments already suffices. -/
public theorem channel_bound (P : Rational.Param)
    {A : Fin σ.n → P.Axis → ℤ}
    (sign : ∀ i j, |A i j| = 1) (mom : Polar.Moments A)
    {H : ℝ} (ht : 40 * (σ.n:ℝ) * σ.B < 3 * log H) :
    40 * (P.k:ℝ)^2 * σ.B < 9 * log H := by
  have hq := sign_fourth sign mom
  rw [Fintype.card_fin] at hq
  have hk : (P.k:ℝ)^2 ≤ 3 * σ.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (axis_bound P)) _).trans hq
  linarith only [mul_le_mul_of_nonneg_right hk σ.B_pos.le,ht]

/-- A fixed power cannot cover unbounded k, even when the channel count
is allowed to vary freely with the digit encoder. -/
public theorem polynomial_cap (P : Rational.Param)
    {A : Fin σ.n → P.Axis → ℤ}
    (sign : ∀ i j, |A i j| = 1) (mom : Polar.Moments A)
    {H : ℝ} (hH : 0 < H) (ht : 40 * (σ.n:ℝ) * σ.B < 3 * log H)
    {m : ℕ} (hm : H ≤ (P.k:ℝ)^m) :
    40 * (P.k:ℝ) * σ.B < 9 * m := by
  have hp := Rational.Probes.k_pos P
  have hl := log_le_log hH hm
  rw [log_pow] at hl
  have hx := mul_le_mul_of_nonneg_left (log_le_self hp.le) (Nat.cast_nonneg (α:=ℝ) m)
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [channel_bound σ P sign mom ht, hl, hx]

#print axioms fixed_height
#print axioms variable_height
#print axioms channel_bound
#print axioms polynomial_cap

end ABCHeight.Barriers
