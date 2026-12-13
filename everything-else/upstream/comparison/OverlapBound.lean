module

public import OverlapGlobal
import Mathlib.Tactic.LinearCombination

/-! A positive correction to the finite entropy bound, uniformly in the field. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace Overlap

lemma allocate {r d : ℕ} (hd : 0 < d) {x u t : ℝ} (hx : x = exp (2*(t-u)))
    (hx₁ : x < 1) (hx₂ : (r:ℝ)*x ≤ (r:ℝ)-d) :
    Budget r d u t (d/(1-x)) (r-d/(1-x)) := by
  have hp := sub_pos.mpr hx₁
  have ha : 0 < (d:ℝ)/(1-x) := div_pos (by positivity) hp
  have he := div_mul_cancel₀ (d:ℝ) hp.ne'
  have hs : (d:ℝ)/(1-x) - d = d/(1-x)*x := by
    linarith only [he]
  refine ⟨ha,sub_nonneg.mpr ((div_le_iff₀ hp).mpr ?_),?_,by ring,?_⟩
  · linarith only [hx₂]
  · have h₀ : 0 < x := hx.symm ▸ exp_pos _
    linarith only [hs,mul_nonneg ha.le h₀.le]
  · rw [← hx]
    linarith only [hs]

end Overlap

variable {K : Type} [Field K] [NumberField K]
    {m n : Type} [Fintype m] [Fintype n]
    {X : Matrix m n K} {d : ℕ} {ζ h : ℝ} {g : Place K → ℝ}

/-- The exact correction is strictly negative. -/
theorem Menu.overlap_balance (A : Menu X d ζ h g) (hd : 0 < d) (hr : d < X.rank) :
    X.rank * (15*ζ*h/32) ≤ d * ((10+ζ/2)*h) + entropy X.rank d / 2 +
      d/2 * log (1 - exp (-(20+ζ)*h)) := by
  let r := X.rank
  let t := -(ζ*h)/2
  let u := 10*h
  let x := exp (-(20+ζ)*h)
  have hh := A.hpos
  have hz := A.positive
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (hd.trans hr)
  have hpos : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hl := A.log_rank (hd.trans hr)
  change log (r:ℝ) ≤ ζ*h/16 at hl
  have hx : x = exp (2*(t-u)) := by unfold x t u; congr 1; ring
  have hx₁ : x < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hh)
  have hj : (r:ℝ)*x ≤ 1 := by
    unfold x
    rw [← exp_log hp,← exp_add,exp_le_one_iff]
    linarith only [hl,hh,A.large]
  have hs : 1 ≤ (r:ℝ)-d := by
    have hu : (d:ℝ)+1 ≤ r := by exact_mod_cast hr
    linarith only [hu]
  have hb := Overlap.allocate hd hx hx₁ (hj.trans hs)
  have hl₀ := Overlap.balance A.toData hr hb
  have hl₁ := hl₀.trans (add_le_add_right (mul_le_mul_of_nonneg_left A.saving hb.nonneg) _)
  have hrl := mul_le_mul_of_nonneg_left hl hp.le
  unfold Overlap.intercept at hl₁
  rw [log_div hpos.ne' (sub_pos.mpr hx₁).ne'] at hl₁
  unfold t x r at hl₁
  unfold r at hrl
  unfold entropy
  linarith only [hl₁,hrl]

theorem Menu.strict_entropy (A : Menu X d ζ h g) (hd : 0 < d) (hr : d < X.rank) :
    X.rank * (15*ζ*h/32) < d * ((10+ζ/2)*h) + entropy X.rank d / 2 := by
  have hx : exp (-(20+ζ)*h) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [A.positive]) A.hpos)
  have hl := log_neg (sub_pos.mpr hx) (sub_lt_self _ (exp_pos _))
  exact (A.overlap_balance hd hr).trans_lt
    (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (by positivity) hl))

#print axioms Menu.overlap_balance
#print axioms Menu.strict_entropy
end ABCHeight.Ratio
