import BrightLogBounds
import BrightCompression

/-!
# Log-convex monomial weights and rational bounds on their cost
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace BrightABC.Quantile

namespace Mass

variable {r : ℕ → ℝ}

lemma convex_mul (hp : ∀ i, 0 < r i) (hz : r 0 = 1)
    (hc : ∀ i, (r (i+1)) ^ 2 ≤ r i * r (i+2)) (i j : ℕ) :
    r i * r j ≤ r (i+j) := by
  let R := fun k => r (k+1) / r k
  have hm : Monotone R := by
    refine monotone_nat_of_le_succ (fun k => ?_)
    apply (div_le_div_iff₀ (hp k) (hp (k+1))).mpr
    rw [← sq, mul_comm (r (k+1+1))]
    exact hc k
  have e (k : ℕ) : r (k+1) = r k * R k := by
    dsimp [R]
    field_simp [(hp k).ne']
  induction j with
  | zero => simp [hz]
  | succ j ih =>
    change r i * r (j+1) ≤ r (i+j+1)
    rw [e (i+j), e j, ← mul_assoc]
    exact mul_le_mul ih (hm (Nat.le_add_left _ _)) (div_pos (hp _) (hp _)).le (hp _).le

lemma tail_sum (hp : ∀ i, 0 < r i) {k : ℕ}
    (ht : ∀ i, k ≤ i → r (i+1) = 3/4 * r i) {Z : ℝ}
    (hz : (∑ i ∈ Finset.range k, r i) + 4 * r k = Z) (N : ℕ) :
    ∑ i ∈ Finset.range N, r i ≤ Z := by
  rcases le_total N k with h | h
  · have hh : ∑ i ∈ Finset.range N, r i ≤ ∑ i ∈ Finset.range k, r i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => (hp i).le)
    linarith [hp k]
  have he : (∑ i ∈ Finset.range N, r i) + 4 * r N = Z := by
    induction N, h using Nat.le_induction with
    | base => exact hz
    | succ i hi ih =>
      rw [Finset.sum_range_succ, ht _ hi]
      linarith
  linarith [hp N]

/-- A lower bound on log x from a short expansion at a dyadic rescaling. -/
lemma log_lower (x : ℝ) (k : ℕ) (u b : Fr) (hx : 0 < x)
    (he : u.val = 1 - (x * 2 ^ k)⁻¹) (hu : 0 ≤ u.val)
    (hc : b.le (u.series 17 0)) :
    b.val - k * 0.6931471808 ≤ log x := by
  have hlt : u.val < 1 := by rw [he]; exact sub_lt_self _ (by positivity)
  have hh := (Fr.val_le hc).trans
    ((Fr.val_series u 17 0).le.trans (Series.lower_nonneg hlt hu))
  rw [he, sub_sub_cancel, log_inv, neg_neg, log_mul hx.ne' (by positivity), log_pow] at hh
  linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)]

lemma log_upper (x : ℝ) (u b : Fr) (hx : 0 < x)
    (he : u.val = 1 - x) (hc : b.le (u.series 9 0)) :
    log x ≤ -b.val := by
  have hlt : u.val < 1 := by rw [he]; exact sub_lt_self _ hx
  have hh := (Fr.val_le hc).trans
    ((Fr.val_series u 9 0).le.trans (Series.lower_odd ⟨4, rfl⟩ hlt))
  rw [he, sub_sub_cancel] at hh
  linarith

end Mass

end BrightABC.Quantile
