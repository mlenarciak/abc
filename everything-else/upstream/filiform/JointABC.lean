module

public import JointCount
import all JointCount
import all MaximumRates
import all OAI.NumberTheory.ABC.Count.Concentration
public import MaximumTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-! A sharper uniform effective radical estimate at unchanged digit cost. -/
@[expose] public section
noncomputable section

namespace ABCHeight.Joint

open OAI.NumberTheory OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open ABC.Witt ABC.Vanishing ABC.Count ABC.Effective.Line Real ABC.Rational

open ABCHeight.Shift (Supply from_bezout)

def length (s : ℕ) := log s + 27868/10000

lemma length_lo {s : ℕ} (hs : 10^10 ≤ (s:ℝ)) : 16 ≤ length s := by
  have hs' : 0 < (s:ℝ) := by linarith
  have hl : 16 ≤ log s := by
    rw [le_log_iff_exp_le hs',show (16:ℝ) = ↑(16:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 3 by linarith only [exp_one_lt_d9]) 16).trans (by linarith only [hs])
  unfold length
  linarith

theorem joint_supply {s : ℕ} (hs : 10^10 ≤ (s:ℝ)) :
    Supply s (1-1280/1000/length s) := by
  intro T hT p _ _ K _ _ _ c
  have hl := length_lo hs
  have hs' : 10^10 ≤ s := by exact_mod_cast hs
  have hl' : 0 < length s := by linarith
  let κ := H s + 2.21
  have hk : length s ≤ κ := by
    unfold length κ
    linarith only [Maximum.harmonic_refined (by omega : 10000 ≤ s)]
  have hk' : 0 < κ := hl'.trans_le hk
  let ε := 1/2/κ
  have hep : 0 < ε := by unfold ε;positivity
  have he' : ε ≤ 1/16 := by
    unfold ε
    rw [div_le_iff₀ hk']
    linarith only [hk,hl]
  have heq : ε * H s = 1/2 - 2.21*ε := by
    have hh : ε * κ = 1/2 := div_mul_cancel₀ _ hk'.ne'
    unfold κ at hh
    linarith only [hh]
  have hs0 : 0 < (s:ℝ) := by linarith only [hs]
  have h8 : 1600 ≤ Real.exp 8 := by
    rw [show (8:ℝ) = (8:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (1600 : ℝ) ≤ 2.7182818283^8).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 8)
  have he : 1600 * (Real.log s - 8 + 1) ≤ s := by
    have := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log s - 8))
      (by norm_num : (0:ℝ) ≤ 1600)).trans
        (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le)
    rwa [← Real.exp_add, add_sub_cancel, Real.exp_log (by positivity)] at this
  have hsize : 100 ≤ ε*s := by
    unfold ε
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    unfold κ
    linarith only [he,hs,Maximum.harmonic_upper (by omega : 2 ≤ s)]
  obtain ⟨f,hf,hd,h⟩ :=
    ABC.Count.Joint.count (D:=T*(p:ℝ)^(s-1)) rfl hsize heq hs' hT hep he' c
  have hε : ε ≤ 1/2/length s := div_le_div_of_nonneg_left (by norm_num) hl' hk
  have hD : 0 ≤ T*(p:ℝ)^(s-1) := by positivity
  refine ⟨f,hf,hd,?_⟩
  intro i
  constructor
  · intro m hm
    refine le_trans ?_ ((h i).1 m hm)
    unfold ABC.Count.Joint.goalWt
    rw [sub_zero,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hD
    simp only [div_eq_mul_inv] at hε ⊢
    linarith only [hε,hep]
  · intro e he _ m hm
    refine le_trans ?_ ((h i).2 e he m hm)
    unfold ABC.Count.Joint.goalBase
    rw [mul_zero,sub_zero,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hD
    have he1 : 0 ≤ (e:ℝ)-1 := sub_nonneg.mpr (Nat.one_le_cast.mpr he)
    have hz := mul_le_mul_of_nonneg_right hε he1
    simp only [div_eq_mul_inv] at hz ⊢
    linarith only [hz]

/-- For every admissible length s, the leading 8/3 can be replaced
by 1280/500. This includes the finite length corrections. -/
theorem improved_bezout_exact (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ))
    (hw : 100 ≤ w) (hws : w ≤ (s:ℝ)) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.bezoutCost s w ≤ log c) :
    (1-1280/1000/(log s+27868/10000))*(log c-log (radical (a*b*c))) <
    (1280/500/(log s+27868/10000)+2/s+56/min (115*w) s)*log c := by
  have hl := length_lo hs
  have hl' : 0 < length s := by linarith
  let u := 3840/4000/length s
  have hu : 0 < u := by unfold u;positivity
  have hu' : u ≤ 1/8 := by
    unfold u
    rw [div_le_iff₀ hl']
    linarith
  have hr : 4/3*u=1280/1000/length s := by unfold u;ring
  have hq : 8/3*u=1280/500/length s := by unfold u;ring
  have hn : Supply s (1-4/3*u) := by rw [hr];exact joint_supply hs
  have h := ABCHeight.Shift.from_bezout_exact shared hs hw hws hu hu' hn ha hb hadd cop hH
  rw [hr,hq] at h
  exact h

theorem improved_bezout (shared : OAI.NumberTheory.ABC.Polar.Shared.SharedInput) {s : ℕ} {w : ℝ} (hs : 10^10 ≤ (s:ℝ))
    (hw : 100 ≤ w) (hws : w ≤ (s:ℝ)) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hadd : a+b=c) (cop : a.Coprime b)
    (hH : Digits.bezoutCost s w ≤ log c) :
    (1-1280/1000/(log s+27868/10000))*(log c-log (radical (a*b*c))) <
    (1280/500/(log s+27868/10000)+58/min (115*w) s)*log c := by
  have hl := length_lo hs
  have hl' : 0 < length s := by linarith
  let u := 3840/4000/length s
  have hu : 0 < u := by unfold u;positivity
  have hu' : u ≤ 1/8 := by
    unfold u
    rw [div_le_iff₀ hl']
    linarith
  have hr : 4/3*u=1280/1000/length s := by unfold u;ring
  have hq : 8/3*u=1280/500/length s := by unfold u;ring
  have hn : Supply s (1-4/3*u) := by rw [hr];exact joint_supply hs
  have h := from_bezout shared hs hw hws hu hu' hn ha hb hadd cop hH
  rw [hr,hq] at h
  exact h

#print axioms improved_bezout_exact
#print axioms improved_bezout
end ABCHeight.Joint
