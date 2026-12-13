import Mathlib.Tactic

/-!
Finite comparisons for prime-power assignments of Gaussian divisors.
All masses and depth ratios are allowed to vary from row to row.
-/

namespace GaussianAllocation

open Finset

variable {ι : Type*}

def mean (s : Finset ι) (w z : ι → ℝ) : ℝ := ∑ i ∈ s, w i * z i

def common (s : Finset ι) (w z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (z i) (z j)

noncomputable def spread (s : Finset ι) (w z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, w i * w j * |z i - z j|

private theorem pair_mean (s : Finset ι) (w x y : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i * y j)) =
      mean s w x * mean s w y := by
  unfold mean
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- A single calculation of the two first moments of a signed assignment. -/
private theorem two_means (s : Finset ι) (w z : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (z i + z j)) = 2 * mean s w z := by
  have hc : mean s w (fun _ => 1) = 1 := by simpa [mean] using hw
  have h := pair_mean s w z (fun _ => 1)
  have k := pair_mean s w (fun _ => 1) z
  simp only [mul_one,hc,one_mul] at h k
  simp_rw [mul_add, sum_add_distrib]
  rw [h,k,two_mul]

/-- Mean absolute difference as the loss in common nonnegative depth. -/
theorem spread_common (s : Finset ι) (w z : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    spread s w z = 2 * (mean s w z - common s w z) := by
  rw [mul_sub,← two_means s w z hw,spread,common]
  simp_rw [mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_total (z i) (z j) with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem signed_distance (x y : ℝ) :
    |x - y| = |x| + |y| -
      2 * (min (max x 0) (max y 0) + min (max (-x) 0) (max (-y) 0)) := by
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  grind

/-- The two Taylor centres account for opposite signs separately. -/
theorem signed_common (s : Finset ι) (w z : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    spread s w z = 2 * (mean s w (fun i => |z i|) -
      (common s w (fun i => max (z i) 0) + common s w (fun i => max (-z i) 0))) := by
  rw [mul_sub,← two_means s w _ hw,spread,common,common,← sum_add_distrib]
  simp_rw [← sum_add_distrib,mul_sum]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [signed_distance]
  ring

#print axioms spread_common
#print axioms signed_common

theorem common_ge_sq (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, z i ∈ Set.Icc (0:ℝ) 1) :
    (mean s w z)^2 ≤ common s w z := by
  rw [sq,← pair_mean,common]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i hi) (hw j hj))
  exact le_min (mul_le_of_le_one_right (hz i hi).1 (hz j hj).2)
    (mul_le_of_le_one_left (hz j hj).1 (hz i hi).2)

/-- The absolute difference of two draws is at most 1/2 on average. -/
theorem spread_half (s : Finset ι) (w f : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, f i ∈ Set.Icc (0:ℝ) 1) :
    spread s w f ≤ 1/2 := by
  rw [spread_common s w f hw]
  linarith only [common_ge_sq s w f hw0 hf, sq_nonneg (2 * mean s w f - 1)]

theorem spread_scale (s : Finset ι) (w z : ι → ℝ) :
    2 * spread s w (fun i => (z i + 1)/2) = spread s w z := by
  unfold spread
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show (z i + 1)/2 - (z j + 1)/2 = (z i - z j)/2 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

/-- The imbalance term is retained even when a cofactor has both orientations. -/
theorem signed_loss (s : Finset ι) (w z : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, |z i| ≤ 1) :
    spread s w (fun i => (z i + 1)/2) ≤ mean s w (fun i => |z i|) -
      ((mean s w (fun i => |z i|))^2 + (mean s w z)^2)/2 := by
  let a := fun i => max (z i) 0
  let b := fun i => max (-z i) 0
  have ha := common_ge_sq s w a hw0 (fun i hi =>
    ⟨le_max_right _ _,max_le (abs_le.mp (hz i hi)).2 zero_le_one⟩)
  have hb := common_ge_sq s w b hw0 (fun i hi =>
    ⟨le_max_right _ _,max_le ((neg_le_abs _).trans (hz i hi)) zero_le_one⟩)
  have h₁ : mean s w (fun i => |z i|) = mean s w a + mean s w b := by
    unfold mean
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change w i * |z i| = _
    rw [← mul_add,abs_eq_max_neg]
    unfold a b
    congr 1
    grind
  have h₂ : mean s w z = mean s w a - mean s w b := by
    unfold mean
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    unfold a b
    congr 1
    grind
  have hh := spread_scale s w z
  rw [signed_common s w z hw,h₁] at hh
  rw [h₁,h₂]
  linarith only [ha,hb,hh]

#print axioms common_ge_sq
#print axioms spread_half
#print axioms spread_scale
#print axioms signed_loss

/-- The common integer factor supplies the difference between the two masses. -/
theorem every_representation (t r h v ℓ : ℝ)
    (hrt : r ≤ t) (ht : t ≤ 1)
    (hv : v ≤ r - (r^2 + h^2)/2)
    (hl : t-v ≤ ℓ) :
    t^2/2 ≤ ℓ ∧ t-r+(r^2 + h^2)/2 ≤ ℓ := by
  have hh := mul_nonneg (sub_nonneg.mpr hrt) (show 0 ≤ 2-t-r by linarith)
  constructor
  · linarith only [hh, hv, hl, sq_nonneg h]
  · linarith only [hl,hv]

theorem boundary (v ℓ : ℝ)
    (hv : v ≤ (1:ℝ)/4 - ((1:ℝ)/4)^2/2) (hl : 1/4 - v ≤ ℓ) :
    1/32 ≤ ℓ := by linarith

theorem coherent_boundary (v ℓ : ℝ)
    (hv : v ≤ (1:ℝ)/4 - ((1:ℝ)/4)^2) (hl : 1/4 - v ≤ ℓ) :
    1/16 ≤ ℓ := by linarith

theorem half_prime (s : Finset ι) (w f : ι → ℝ) (p : ι) (hp : p ∈ s)
    (hw : ∑ i ∈ s, w i = 1) (hf : f p = 1/2)
    (h0 : ∀ i ∈ s, i ≠ p → f i = 0) :
    spread s w f = w p * (1 - w p) := by
  have hm : mean s w f = w p * (1/2) := by
    unfold mean
    rw [sum_eq_single_of_mem p hp (fun i hi h => by rw [h0 i hi h,mul_zero]),hf]
  have hc : common s w f = w p * w p * (1/2) := by
    unfold common
    rw [sum_eq_single_of_mem p hp]
    · rw [sum_eq_single_of_mem p hp]
      · rw [hf,min_self]
      · intro j hj ne
        rw [hf,h0 j hj ne,min_eq_right (by norm_num : (0:ℝ) ≤ 1/2),mul_zero]
    · intro i hi ne
      refine sum_eq_zero fun j hj => ?_
      have ht : 0 ≤ f j := by
        by_cases k : j = p
        · rw [k,hf]; norm_num
        · rw [h0 j hj k]
      rw [h0 i hi ne,min_eq_left ht,mul_zero]
  rw [spread_common s w f hw,hm,hc]
  ring

theorem prime_boundary (ℓ : ℝ)
    (hx : 3/4 - ℓ ≤ (3/4)*(1-3/4)) : 9/16 ≤ ℓ := by linarith

#print axioms every_representation
#print axioms boundary
#print axioms coherent_boundary
#print axioms half_prime
#print axioms prime_boundary
end GaussianAllocation
