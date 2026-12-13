module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
Sharp cost of a common quadratic majorant for the three systems of
homogeneity-stride tests in the continuous second-moment model. The
barrier applies to this explicitly defined model only.
-/
@[expose] public section
noncomputable section

namespace ABCHeight.Envelope
open Finset

def harmonic (j : ℕ) : ℝ := ∑ e ∈ Icc 2 j, (e:ℝ)⁻¹

def r : ℝ := 376549681 / 853526520
def gap : ℝ := 272172251 / 853526520
def factor : ℝ := 125187371 / 71127210
def ratio : ℝ := 945567361 / 320072445

/-- Cost of the affine piece m·x − b against the quadratic of curvature 1/(4u). -/
def Covers (u z h m b : ℝ) : Prop :=
  ∀ x : ℝ, 4*u*(m*x-b) ≤ (x-z)^2 + 4*u*h

lemma covers_iff {u z h m b : ℝ} (hu : 0 < u) :
    Covers u z h m b ↔ u*m^2 + z*m - h ≤ b := by
  constructor
  · intro hc
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4*u by positivity)
    linear_combination hc (z+2*u*m)
  · intro h₁ x
    linear_combination 4*u * h₁ + sq_nonneg (x-z-2*u*m)

/-- Feasibility in the closure of the common quadratic-majorant model.
The center is −m and V is the limiting normalized variance. -/
structure Model (V α β m u z h : ℝ) : Prop where
  hu : 0 < u
  hh : 0 ≤ h
  one : u - z - h ≤ α
  many : ∀ j : ℕ, 2 ≤ j →
    u * harmonic j ^ 2 + z * harmonic j - h ≤ (β-α) * ((j:ℝ)-1)
  moment : 3 * (4*u*h + V + (m+z)^2) ≤ 8*u*m

lemma h10 : harmonic 10 = 4861/2520 := by
  norm_num [harmonic, show Icc 2 10 = {2,3,4,5,6,7,8,9,10} by decide]

lemma h11 : harmonic 11 = 55991/27720 := by
  norm_num [harmonic, show Icc 2 11 = {2,3,4,5,6,7,8,9,10,11} by decide]

/-- A dual certificate supported only at the two neighboring tail cutoffs 10 and 11. -/
theorem lower {α β m u z h t : ℝ} (hm : Model (ratio*t^2) α β m u z h) :
    factor * t ≤ β := by
  have ha := hm.many 10 (by decide)
  have hb := hm.many 11 (by decide)
  rw [h10, Nat.cast_ofNat] at ha
  rw [h11, Nat.cast_ofNat] at hb
  have hu := hm.hu
  have hh := hm.hh
  have hc := hm.moment
  unfold ratio at hc
  apply le_of_mul_le_mul_left _ hu
  unfold factor
  linear_combination
    u * hm.one +
    (956374912249 / 29114964612551) * u * ha +
    (2050759040231 / 29114964612551) * u * hb +
    (375562113 / 3782269444) * hc +
    (375562113 / 3782269444) * 3 * sq_nonneg (m+z-4*u/3) +
    (125187371 / 142254420) * sq_nonneg (u-t) +
    (2569700499118 / 29114964612551) * u * hh

lemma harmonic_step (j : ℕ) (hj : 2 ≤ j) :
    harmonic (j+1) = harmonic j + ((j:ℝ)+1)⁻¹ := by
  unfold harmonic
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma harmonic_bound (j : ℕ) (hj : 2 ≤ j) :
    harmonic j ^ 2 ≤ r * harmonic j + gap * ((j:ℝ)-1) := by
  by_cases hj' : 10 ≤ j
  · suffices harmonic j ^ 2 ≤ r * harmonic j + gap * ((j:ℝ)-1) ∧
        2 * harmonic j - r + ((j:ℝ)+1)⁻¹ ≤ gap * ((j:ℝ)+1) from this.1
    clear hj
    induction j, hj' using Nat.le_induction with
    | base => norm_num [r, gap, h10]
    | succ j hj ih =>
      rw [harmonic_step j (by omega), Nat.cast_add, Nat.cast_one]
      have hj' : 10 ≤ (j:ℝ) := by exact_mod_cast hj
      have h₁ : ((j:ℝ)+1)⁻¹ ≤ 1/11 := by field_simp; linarith
      have h₂ : ((j:ℝ)+1+1)⁻¹ ≤ 1/12 := by field_simp; linarith
      have hh := mul_le_mul_of_nonneg_right ih.2
        (show 0 ≤ ((j:ℝ)+1)⁻¹ by positivity)
      rw [mul_assoc gap, mul_inv_cancel₀ (by positivity : (j:ℝ)+1 ≠ 0)] at hh
      constructor
      · linarith only [ih.1, hh]
      · linarith only [ih.2, h₁, h₂, (by norm_num [gap] : 1/11+1/12 ≤ gap)]
  · interval_cases j
    · norm_num [r, gap, harmonic, show Icc 2 2 = {2} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 3 = {2,3} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 4 = {2,3,4} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 5 = {2,3,4,5} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 6 = {2,3,4,5,6} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 7 = {2,3,4,5,6,7} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 8 = {2,3,4,5,6,7,8} by decide]
    · norm_num [r, gap, harmonic, show Icc 2 9 = {2,3,4,5,6,7,8,9} by decide]

/-- For any variance scale, all affine pieces are covered at equality
in the moment budget. The maximum is achieved at both 10 and 11. -/
theorem sharp {t : ℝ} (ht : 0 < t) :
    Model (ratio*t^2) ((1+r)*t) (factor*t) ((4/3+r)*t) t (-r*t) 0 := by
  constructor
  · exact ht
  · exact le_rfl
  · exact le_of_eq (by ring)
  · intro j hj
    rw [show factor = 1+r+gap by norm_num [r, gap, factor]]
    linear_combination t * harmonic_bound j hj
  · unfold r ratio
    exact le_of_eq (by ring)


/-- The linear Witt-energy profile gives V=π²/6 in this normalization. -/
def unitScale : ℝ := Real.sqrt (Real.pi^2 / 6 / ratio)

lemma scale_pos : 0 < unitScale := by
  unfold unitScale ratio
  positivity

lemma scaled : ratio * unitScale^2 = Real.pi^2 / 6 := by
  have hp : 0 < ratio := by norm_num [ratio]
  unfold unitScale
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hp.ne']

theorem coefficient_bounds :
    3.94001753 < 3 * factor * unitScale ∧ 3 * factor * unitScale < 3.94001754 := by
  have hf : 0 < factor := by norm_num [factor]
  have hs := scale_pos
  have hscale := scaled
  have hgt := pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (by decide : (2:ℕ) ≠ 0)
  have hlt := pow_lt_pow_left₀ Real.pi_lt_d20 Real.pi_pos.le (by decide : (2:ℕ) ≠ 0)
  unfold ratio at hscale
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    unfold factor
    linarith only [hgt, hscale]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    unfold factor
    linarith only [hlt, hscale]

theorem standard_floor {α β m u z h : ℝ} (hm : Model (Real.pi^2 / 6) α β m u z h) :
    3.94001753 < 3 * β := by
  rw [← scaled] at hm
  linarith only [lower hm, coefficient_bounds.1]

#print axioms lower
#print axioms sharp
#print axioms standard_floor
#print axioms coefficient_bounds

end ABCHeight.Envelope
