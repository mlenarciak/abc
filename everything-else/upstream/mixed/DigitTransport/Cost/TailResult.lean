module

/- Modified from OpenAI, openai/math, revision 0a7d702, Apache-2.0.
   Adapted for the revised parameters, masks, and transport schedule.
   See digit_sources.py and digits.patch for the complete changes. -/

public import DigitTransport.Cost.TailSpec
import DigitTransport.Cost.SlantedRectangle
import DigitTransport.Cost.TiltRate
import DigitTransport.Cost.SupportRanks
import DigitTransport.Cost.SupportSum
import OAI.NumberTheory.ABC.Cost.UpperBasic
import DigitTransport.ScaleLogs

noncomputable section

namespace OAI.NumberTheory.ABC.DigitTransport.Cost
open OAI.NumberTheory.ABC.Cost

open Fintype (card)
open Real (log exp)

open TiltRate

variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

variable (J : Finset (Fin σ.n))

private abbrev stack :=
  Supported.block d.minus d.plus (fun i j => Transport.red p (d.R i j))
    r.Fminus r.Fplus J

private abbrev markedStack :=
  tagged (fun y (j : J) => d.plus (y j.val)) (stack d r J)

private def saving (σ : Scale) (j : ℝ) :=
  2 * σ.n + j / 2 * (-σ.lam * σ.B)

private theorem horizontal_rank (hj : σ.beta * σ.n < J.card)
    (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (markedStack d r J)).rank ≤
      exp (saving σ J.card + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp ((J.card / 2 : ℝ) * (-σ.kappa * σ.B)) ≤
      exp ((J.card / 2 : ℝ) * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ J.card hj.le)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * (J.card / 2 : ℝ) ≤ J.card := le_of_eq (by ring)
  have raw := Supported.horizontal J d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  have rank_bound := rank_hcut_tagged (fun y (j : J) => d.plus (y j.val)) raw
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [markedStack, stack, saving, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (markedStack d r J)).rank ≤
      exp (labelCost σ + (σ.n * σ.B + log (card (J → d.Plus)))) := by
  unfold markedStack stack
  refine le_trans (Supported.vertical ..) ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, Real.exp_nat_mul]
  gcongr
  exact Real.le_exp_of_log_le d.size_minus

private theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * (σ.S ^ 3 * packetScale σ.S / 25000000) + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

/-- Recenter the tail and price each nonzero term with its own mask set. -/
public theorem tailSpec : TailSpec := by
  intro K _ _ σ d p _ r R w n mid hw hn
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  apply Supported.combine σ.scene R σ.beta d.minus d.plus
    (fun i j => Transport.red p (d.R i j)) r.Fminus r.Fplus
  intro J hj
  have hm : 0 ≤ log (card (J → d.Plus)) := Real.log_nonneg (by
    exact_mod_cast Fintype.card_pos (α := J → d.Plus))
  have hm' : log (card (J → d.Plus)) ≤ J.card * (σ.scene.g * σ.B) := by
    simp only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left d.size_plus (Nat.cast_nonneg _)
  have hc : Nat.card ((Fin σ.n → r.B) × d.DN × (Fin σ.N × d.DN) ×
      (Fin σ.n → r.V) × (J → d.Plus)) ≤ n := by
    refine le_trans ?_ hn
    simp only [Fintype.card_prod, Data.PlusN, Fintype.card_fun,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_coe]
    have hjn : J.card ≤ σ.n := by simpa using J.card_le_univ
    gcongr
  apply (R.cheap_slanted σ.scene (u_nonneg σ) (u_le_g σ) mid hw hc
    (horizontal_rank d r J hj hN) (vertical_rank d r J hN)).mono
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact TiltRate.budget σ _ _ _ _ _ (aspect d r) hm hm' hj.le

end OAI.NumberTheory.ABC.DigitTransport.Cost
