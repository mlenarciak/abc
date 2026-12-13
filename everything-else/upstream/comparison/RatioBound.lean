module

public import RatioGlobal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination

/-! The exact finite upper inequality in the entrywise menu normalization. -/
@[expose] public section
noncomputable section
namespace ABCHeight.Ratio

open Real Matrix Finset NumberField
open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
    {m n : Type} [Fintype m] [Fintype n]
    {X : Matrix m n K} {d : ℕ} {ζ h : ℝ} {g : Place K → ℝ}

/-- The assumptions are those of the matrix specialization of Menu,
with a uniform upper bound d on each local approximant rank. -/
structure Menu (X : Matrix m n K) (d : ℕ) (ζ h : ℝ) (g : Place K → ℝ) : Prop
    extends Data X d (10*h) g where
  positive : 0 < ζ
  large : 16 ≤ ζ*h
  size : log (Nat.card (m × n)) ≤ ζ*h/8
  saving : Gauge.mean g ≤ -ζ*h/2

def bound (ζ h : ℝ) := (10+ζ/2)/(15*ζ/32-log 2/(2*h))

def limiting (ζ : ℝ) := (16/15)*(1+20/ζ)

namespace Menu

omit [Fintype m] in
theorem hpos (A : Menu X d ζ h g) : 0 < h := by
  by_contra! hh
  linarith only [A.large,mul_nonpos_of_nonneg_of_nonpos A.positive.le hh]

omit [Fintype m] in
theorem budget_pos (A : Menu X d ζ h g) : 0 < 15*ζ*h/32-log 2/2 := by
  linarith only [A.large,Real.log_two_lt_d9]

theorem log_rank (A : Menu X d ζ h g) (hr : 0 < X.rank) :
    log X.rank ≤ ζ*h/16 := by
  have hh : (X.rank:ℝ)^2 ≤ Nat.card (m × n) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,sq]
    exact_mod_cast Nat.mul_le_mul X.rank_le_card_height X.rank_le_card_width
  have he := (log_le_log (by positivity) hh).trans A.size
  rw [log_pow] at he
  push_cast at he
  linarith only [he]

/-- The subleading term is half the binary entropy times the rank. -/
theorem entropy_balance (A : Menu X d ζ h g) (hd : 0 < d) (hr : d < X.rank) :
    X.rank * (15*ζ*h/32) ≤ d * ((10+ζ/2)*h) + entropy X.rank d / 2 := by
  have hh := A.toData.balance (hd.trans hr) hr.le (log d/2) (log ((X.rank:ℝ)-d)/2)
  rw [cost_entropy hd hr] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left A.saving
    (sub_nonneg.mpr (Nat.cast_le.mpr hr.le)),
    mul_le_mul_of_nonneg_left (A.log_rank (hd.trans hr)) (Nat.cast_nonneg X.rank)]

/-- A uniform form which includes zero approximants and zero targets. -/
theorem rank_balance (A : Menu X d ζ h g) :
    X.rank * (15*ζ*h/32-log 2/2) ≤ d * ((10+ζ/2)*h) := by
  rcases le_or_gt X.rank d with hr|hr
  · have hb : 15*ζ*h/32-log 2/2 ≤ (10+ζ/2)*h := by
      linarith only [A.hpos,A.large,Real.log_two_gt_d9]
    exact mul_le_mul (Nat.cast_le.mpr hr) hb A.budget_pos.le (Nat.cast_nonneg _)
  have he := lt_of_le_of_lt (Nat.zero_le d) hr
  have hh := A.toData.balance he hr.le 0 0
  rw [cost_zero _ _ he] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left A.saving
    (sub_nonneg.mpr (Nat.cast_le.mpr hr.le)),
    mul_le_mul_of_nonneg_left (A.log_rank he) (Nat.cast_nonneg X.rank)]

theorem positive_rank (A : Menu X d ζ h g) (hr : 0 < X.rank) : 0 < d := by
  by_contra! hd
  have hh := A.rank_balance
  rw [Nat.eq_zero_of_le_zero hd,Nat.cast_zero,zero_mul] at hh
  exact (not_lt_of_ge hh) (mul_pos (Nat.cast_pos.mpr hr) A.budget_pos)

theorem rank_bound (A : Menu X d ζ h g) (hr : 0 < X.rank) :
    (X.rank:ℝ)/d ≤ bound ζ h := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (A.positive_rank hr)
  have hh := A.hpos
  have he : 15*ζ/32-log 2/(2*h) = (15*ζ*h/32-log 2/2)/h := by field_simp
  rw [bound,he,div_div_eq_mul_div,div_le_div_iff₀ hd A.budget_pos,mul_comm _ (d:ℝ)]
  exact A.rank_balance

end Menu

#print axioms Menu.rank_bound
#print axioms Menu.entropy_balance
end ABCHeight.Ratio
