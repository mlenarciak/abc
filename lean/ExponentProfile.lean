import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite version of the exponent-profile integration.
An exponent of logarithmic size e contributes weight w at each mesh level
strictly below e. A linear lower bound on the layer sums therefore gives
a quadratic lower bound on the total weighted logarithmic cost.
-/

namespace ExponentProfile

open Finset

/-- A prime in the block which exceeds the block length occurs in the
numerator of the binomial coefficient and misses both factorials. -/
theorem prime_block_factor {p n Y : ℕ} (hp : Nat.Prime p) (hY : Y < p)
    (hn : n < p) (hu : p ≤ n + Y) :
    p ∣ (n + Y).choose Y := by
  have hh : p ∣ (n + Y).factorial := hp.dvd_factorial.mpr hu
  rw [← Nat.add_choose_mul_factorial_mul_factorial n Y] at hh
  have h1 := (hp.dvd_mul.mp hh).resolve_right (mt hp.dvd_factorial.mp (not_le.mpr hY))
  exact (hp.dvd_mul.mp h1).resolve_right (mt hp.dvd_factorial.mp (not_le.mpr hn))

/-- The arithmetic input to the upper bound for the number of primes in
a short block of admissible interpolation steps. -/
theorem prime_block_product {n Y : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ Y < p ∧ n < p ∧ p ≤ n + Y) :
    (∏ p ∈ s, p) ∣ (n + Y).choose Y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨h, hY, hn, hu⟩ := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Nat.Prime q ∧ Y < q ∧ n < q ∧ q ≤ n + Y :=
      fun q hq => hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (∏ q ∈ s, q) := by
      exact Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (Nat.coprime_primes h (ht q hq).1).mpr (by
          intro e
          exact hp (e.symm ▸ hq)))
    rw [prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd (prime_block_factor h hY hn hu) (ih ht)

lemma single_profile (w e h : ℝ) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hh : 0 ≤ h) (k : ℕ) :
    h * (∑ j ∈ range k, if (j+1 : ℝ) * h < e then w else 0) ≤ w * e := by
  induction k with
  | zero => simpa using mul_nonneg hw he
  | succ k ih =>
    rw [sum_range_succ]
    split_ifs with hk
    · have hsum : (∑ j ∈ range k, if (j+1 : ℝ) * h < e then w else 0) ≤ (k : ℝ) * w := by
        calc
          _ ≤ ∑ _ ∈ range k, w := sum_le_sum (by
            intro j _
            split_ifs
            · exact le_rfl
            · exact hw)
          _ = _ := by simp
      calc
        _ ≤ h * ((k:ℝ)*w + w) := mul_le_mul_of_nonneg_left (add_le_add_left hsum w) hh
        _ = w*((k+1:ℝ)*h) := by ring
        _ ≤ w*e := mul_le_mul_of_nonneg_left hk.le hw
    · simpa using ih

lemma linear_profile_sum (P h : ℝ) (k : ℕ) :
    ∑ j ∈ range k, (P - (j+1:ℝ)*h) =
    (k:ℝ)*P - k*(k+1:ℝ)*h/2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- Finite mesh lower bound. Only positivity of the weights and logarithms
and the stated lower bounds for the individual levels are used. -/
theorem weighted_profile {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, 0 ≤ e i)
    (P h : ℝ) (hh : 0 ≤ h) (k : ℕ)
    (hl : ∀ j ∈ range k, P - (j+1:ℝ)*h ≤
      ∑ i ∈ s, if (j+1:ℝ)*h < e i then w i else 0) :
    h * ((k:ℝ)*P - k*(k+1:ℝ)*h/2) ≤ ∑ i ∈ s, w i * e i := by
  rw [← linear_profile_sum]
  calc
    _ ≤ h * ∑ j ∈ range k, ∑ i ∈ s, if (j+1:ℝ)*h < e i then w i else 0 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hl) hh
    _ = ∑ i ∈ s, h * ∑ j ∈ range k, if (j+1:ℝ)*h < e i then w i else 0 := by
      rw [sum_comm, mul_sum]
    _ ≤ _ := sum_le_sum (fun i hi => single_profile _ _ _ (hw i hi) (he i hi) hh k)

/-- Choosing the last level at or just below P loses at most h P / 2. -/
theorem quadratic_profile {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (he : ∀ i ∈ s, 0 ≤ e i)
    (P h : ℝ) (hh : 0 ≤ h) (k : ℕ)
    (hlo : (k:ℝ)*h ≤ P) (hhi : P ≤ (k+1:ℝ)*h)
    (hl : ∀ j ∈ range k, P - (j+1:ℝ)*h ≤
      ∑ i ∈ s, if (j+1:ℝ)*h < e i then w i else 0) :
    P * (P-h) / 2 ≤ ∑ i ∈ s, w i * e i := by
  apply le_trans _ (weighted_profile s w e hw he P h hh k hl)
  have hc := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith only [hc]

end ExponentProfile
