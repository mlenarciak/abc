module

public import OAI.NumberTheory.ABC.HeightPrice.Offers
import all OAI.NumberTheory.ABC.HeightPrice.Offers
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Amp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
A matching tilted bound for the archimedean norm of the discarded words.
Adapted from OpenAI, openai/math 0a7d702, HeightPrice/Offers and
Price/Height/Amp (Apache-2.0), with a free tilt at infinity.
-/

public section
noncomputable section

namespace ABCHeight.Tilt

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

variable {K X : Type} [Field K] [Finite X]
variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}
variable {T U : X → K} {h p θ : ℝ}

/-- A binomial moment on the set of binary words. -/
private lemma sum_moment (n : ℕ) (a d : ℝ) :
    (∑ f : Fin n → Bool, exp (n*a + count f*d)) =
      (exp a * (1 + exp d)) ^ n := by
  let c (b : Bool) := exp (cond b (a+d) a)
  have he : exp a * (1+exp d) = ∑ b, c b := by simp [c, exp_add]; ring
  have hh : (∑ b, c b) ^ n = ∏ _i : Fin n, ∑ b, c b := by simp
  rw [he, hh, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← sum_letters, exp_sum]

theorem low_bound {E Z : X → K} {a d q : ℝ} (n : ℕ) (θ : ℝ) (w : InfinitePlace K)
    (hq : 0 ≤ q) (hE : archEu w E ≤ exp a) (hZ : archEu w Z ≤ exp (a + d)) :
    archEu w (low E Z n θ) ≤ exp (n * (a + θ*q + log (1 + exp (d-q)))) := by
  unfold low part
  refine (archEu_sum_le w _ _).trans ?_
  refine le_trans (b := ∑ f : Fin n → Bool, exp (n*(a+θ*q) + count f*(d-q))) ?_ ?_
  · refine Finset.sum_le_sum (fun f _ => ?_)
    split
    · rename_i hf
      refine le_trans (b := exp (n*a+count f*d)) ?_ (exp_le_exp.mpr ?_)
      · rw [← sum_letters, exp_sum, archEu_tpi]
        refine Finset.prod_le_prod₀ (fun _ _ => archEu_nonneg ..) (fun i _ => ?_)
        cases f i
        · exact hE
        · exact hZ
      · linarith only [mul_le_mul_of_nonneg_right hf.le hq]
    · simpa using (exp_pos _).le
  · rw [sum_moment, exp_nat_mul, exp_add _ (log _), exp_log (by positivity)]

/-- One fifth of a nat pays for both the sum and the triangle inequality. -/
theorem sum_fee (hθ : θ ≤ 1/25) :
    θ * log 50 + log (1 + exp (log 2 - log 50)) ≤ 1/5 := by
  have he : log 50 ≤ 4 := by
    refine (log_le_iff_le_exp (by norm_num)).mpr ?_
    have hl := Real.exp_one_gt_d9
    rw [show (4:ℝ) = 4*(1:ℝ) by norm_num, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, exp_nat_mul]
    exact le_trans (by norm_num : (50:ℝ) ≤ (2.7182818283 : ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) hl.le _)
  rw [exp_sub, exp_log (by norm_num), exp_log (by norm_num)]
  linarith only [he, mul_le_mul_of_nonneg_right hθ (log_nonneg (by norm_num : (1:ℝ) ≤ 50)),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+2/50)]

variable [NumberField K]

@[expose] noncomputable def mix (v : Place K) (θ a b : ℝ) : ℝ :=
  (1-θ)*a + θ*b + Gauge.arch v (1/5)

variable {v : Place K} {a b : ℝ}

theorem cut_norm (hE : Bound v (T - U) a) (hT : Bound v T b)
    (hab : a ≤ b) (hθ : θ ≤ 1/25) (n : ℕ) :
    Bound v (tpow T n - cut T U n θ) (n * mix v θ a b) := by
  have he := tpow_split (T - U) U n θ
  rw [sub_add_cancel] at he
  rw [he, cut, add_sub_cancel_right]
  cases v with
  | fin v =>
    have hU : Bound (.fin v) U (a + (b - a)) := by
      have hh := hT.add (hE.neg.mono hab)
      rw [ga_fin] at hh
      simpa using hh
    rw [mix, ga_fin, add_zero, show (1 - θ) * a + θ * b = a + θ * (b - a) by ring]
    exact fin_low n θ v (sub_nonneg.mpr hab) hE hU
  | inf w =>
    have hU : archEu w U ≤ exp (a + (b - a + log 2)) := by
      have hh : archEu w (T + -(T - U)) ≤ archEu w T + archEu w (-(T - U)) := by
        simpa [add_comm] using archEu_sum_le w Finset.univ
          (fun d : Bool => cond d T (-(T - U)))
      have ht := hh.trans (add_le_add hT (hE.neg.mono hab))
      rw [show a + _ = b + log 2 by ring, exp_add, exp_log (by norm_num), mul_two]
      simpa using ht
    rw [mix, ga_inf]
    have hq : 0 ≤ b-a+log 50 := add_nonneg (sub_nonneg.mpr hab)
      (log_nonneg (by norm_num))
    refine (low_bound n θ w hq hE hU).trans (exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show b-a+log 2-(b-a+log 50) = log 2-log 50 by ring]
    linarith only [sum_fee hθ]

end ABCHeight.Tilt
