import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic checks for successive transports

The analytic proof groups coefficients of equal integral weight using a marker t.
A Laurent transport with pole bound a becomes an ordinary matrix after scaling
by t^a. Its inverse is scaled separately using its own pole bound b.

The nonvanishing result below applies to arbitrary sequences of such cleared
matrices. It allows a discarded tail in each bin and possible cancellation
between all the bins. The required tail divisibilities, estimates on the
pole orders, and existence of a suitable auxiliary polynomial belong to
the written proof.

The other checks treat simultaneous row actions on the transport jets and
the common denominator exponent in the presence of negative Laurent powers.
-/

namespace MultiscaleTransport

open Matrix Finset

section Symmetry

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Row changes cancel on the diagonal, including for a matrix of
divided derivatives transformed by the same row action. -/
theorem diagonal_fixed (σ : R →+* R) (H B J P : Matrix ι ι R)
    (hBH : B * H = 1) (hHB : H * B = 1)
    (hH : σ.mapMatrix H = P * H) (hJ : σ.mapMatrix J = P * J) :
    σ.mapMatrix (B * J) = B * J := by
  have inv : σ.mapMatrix B * P = B := by
    calc
      _ = σ.mapMatrix B * P * (H * B) := by rw [hHB, mul_one]
      _ = (σ.mapMatrix B * (P * H)) * B := by rw [← mul_assoc, ← mul_assoc]
      _ = B := by rw [← hH, ← map_mul, hBH, map_one, one_mul]
  rw [map_mul, hJ, ← mul_assoc, inv]

end Symmetry

section Filtration

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [IsDomain R]

def Deep (t : R) (n : ℕ) (v : ι → R) : Prop := ∀ i, t ^ n ∣ v i

omit [DecidableEq ι] [IsDomain R] in
private theorem mul_deep (t : R) (n : ℕ) (M : Matrix ι ι R)
    {v : ι → R} (h : Deep t n v) : Deep t n (M *ᵥ v) := by
  intro i
  simp only [mulVec, dotProduct]
  exact dvd_sum (fun j _ => (h j).mul_left (M i j))

omit [Fintype ι] [DecidableEq ι] [IsDomain R] in
/-- If every discarded bin vanishes to sufficient order, their sum does too. -/
theorem bins_deep (t : R) (n : ℕ) {κ : Type*} (s : Finset κ)
    (v : κ → ι → R) (h : ∀ i ∈ s, Deep t n (v i)) :
    Deep t n (∑ i ∈ s, v i) := by
  intro j
  rw [Finset.sum_apply]
  exact dvd_sum (fun i hi => h i hi j)

/-- One truncation cannot kill a low-order input. The loss of order in
pulling the output back is the pole bound b of the inverse. -/
theorem pullback (t : R) (ht : t ≠ 0) (m a b : ℕ)
    (C B : Matrix ι ι R) (Y Z E : ι → R)
    (hBC : B * C = t ^ (a + b) • (1 : Matrix ι ι R))
    (hcut : C *ᵥ Y = t ^ a • Z + E)
    (hE : Deep t (a + b + m) E) (hZ : Deep t (m + b) Z) :
    Deep t m Y := by
  have hsum : Deep t (a + b + m) (t ^ a • Z + E) := by
    intro i
    apply dvd_add _ (hE i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show a+b+m = a+(m+b) by omega, pow_add]
    exact mul_dvd_mul_left (t^a) (hZ i)
  rw [← hcut] at hsum
  have h := mul_deep t _ B hsum
  rw [mulVec_mulVec, hBC, smul_mulVec, one_mulVec] at h
  intro i
  obtain ⟨w, hw⟩ := h i
  refine ⟨w, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (a+b) ht)
  simpa only [Pi.smul_apply, smul_eq_mul, pow_add t (a+b) m, mul_assoc] using hw

/-- All iterated truncations retain a nonzero output, without any requirement
that the low-order witnesses in different individual bins are compatible. -/
theorem successive_nonzero (t : R) (ht : t ≠ 0) (n : ℕ)
    (a b m : ℕ → ℕ) (C B : ℕ → Matrix ι ι R) (Y E : ℕ → ι → R)
    (hm : ∀ j < n, m (j+1) = m j + b j)
    (hBC : ∀ j < n, B j * C j = t ^ (a j + b j) • (1 : Matrix ι ι R))
    (hcut : ∀ j < n, C j *ᵥ Y j = t ^ a j • Y (j+1) + E j)
    (hE : ∀ j < n, Deep t (a j + b j + m j) (E j))
    (hY : ¬ Deep t (m 0) (Y 0)) :
    Y n ≠ 0 := by
  have step : ∀ j ≤ n, ¬ Deep t (m j) (Y j) := by
    intro j hj
    induction j with
    | zero => exact hY
    | succ j ih =>
      have hj' : j < n := hj
      intro h
      rw [hm j hj'] at h
      exact ih hj'.le (pullback t ht (m j) (a j) (b j) (C j) (B j)
        (Y j) (Y (j+1)) (E j) (hBC j hj') (hcut j hj') (hE j hj') h)
  intro h
  apply step n le_rfl
  rw [h]
  exact fun _ => dvd_zero _

end Filtration

section Exponents

/-- The nonnegative label bound holds for negative exponents too. -/
theorem label_cap (k h W : ℤ) (hW : 0 < W) :
    k*h < (max 0 (k*h/W) + 1) * W := by
  have h₁ := Int.emod_add_mul_ediv (k*h) W
  have h₂ := Int.emod_lt_of_pos (k*h) hW
  have h₃ := mul_le_mul_of_nonneg_left (le_max_right 0 (k*h/W)) hW.le
  linarith

/-- All ordinary monomial derivatives in a retained term have one common
denominator bound. Each processed coordinate costs at most one extra bin. -/
theorem denominator_cap {ι : Type*} (s : Finset ι) (k h r : ι → ℤ)
    (W N F : ℤ) (hW : 0 < W)
    (hh : ∀ i ∈ s, 0 ≤ h i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hcut : F + (∑ i ∈ s, max 0 (k i*h i/W)) * W ≤ N*W) :
    F + ∑ i ∈ s, (k i-r i)*h i ≤ (N + s.card) * W := by
  have hsum : (∑ i ∈ s, (k i-r i)*h i) ≤
      ∑ i ∈ s, (max 0 (k i*h i/W)+1)*W := by
    apply sum_le_sum
    intro i hi
    have hc := label_cap (k i) (h i) W hW
    have hz := mul_nonneg (hr i hi) (hh i hi)
    linarith
  rw [← Finset.sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith

end Exponents

section SquareCofactor

variable {S : Type*} [CommRing S]

/-- A unit logarithmic partial of the coefficient polynomial excludes
every nonunit square divisor. Only the product rule is needed. -/
theorem squarefree_of_unit_derivative (δ : S → S)
    (rule : ∀ a b, δ (a*b) = a * δ b + δ a * b)
    {D : S} (hd : IsUnit (δ D)) : Squarefree D := by
  intro t ht
  apply isUnit_of_dvd_unit _ hd
  obtain ⟨z, rfl⟩ := ht
  rw [rule, rule]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (dvd_mul_right t t) _
  · exact dvd_mul_of_dvd_left
      (dvd_add (dvd_mul_right t (δ t)) (dvd_mul_left t (δ t))) _

/-- On a Laurent family the equation is D A = b Y² where b is a unit. -/
theorem square_divides_coefficient [IsDomain S] [DecompositionMonoid S]
    {D A b Y : S} (hD : Squarefree D) (hb : IsUnit b)
    (he : D * A = b * Y^2) : D ∣ A := by
  have h : D ∣ Y^2 := by
    obtain ⟨r, hr⟩ := (hb.dvd : b ∣ 1)
    exact ⟨A*r, by rw [← mul_assoc, he]; calc
      _ = 1 * Y^2 := (one_mul _).symm
      _ = _ := by rw [hr]; ring⟩
  obtain ⟨c, rfl⟩ := (hD.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp h
  exact ⟨b * c^2, mul_left_cancel₀ hD.ne_zero (he.trans (by ring))⟩

/-- If the evaluated Laurent divisibility descends to an integer one,
the whole removed square divides the fixed multiplier. -/
theorem removed_square {F m p b : ℕ} (hm : 0 < m)
    (he : F = m*p^2) (hd : F ∣ b*m) : p^2 ∣ b := by
  rw [he, mul_comm b m] at hd
  exact Nat.dvd_of_mul_dvd_mul_left hm hd

end SquareCofactor

/-- Split an exact signed relation at a gap larger than the total
coefficient cost. This applies after subtracting the least exponent. -/
theorem cut_at_gap {ι : Type*} (L U : Finset ι) (c : ι → ℤ) (e : ι → ℕ)
    (q : ℤ) (hq : 1 ≤ q) (a b : ℕ)
    (hl : ∀ i ∈ L, e i ≤ a) (hu : ∀ i ∈ U, a + b ≤ e i)
    (hc : ∑ i ∈ L, |c i| < q ^ b)
    (hr : (∑ i ∈ L, c i * q ^ e i) + (∑ i ∈ U, c i * q ^ e i) = 0) :
    (∑ i ∈ L, c i * q ^ e i) = 0 ∧ (∑ i ∈ U, c i * q ^ e i) = 0 := by
  have hd : q^(a+b) ∣ ∑ i ∈ L, c i * q ^ e i := by
    rw [eq_neg_of_add_eq_zero_left hr, dvd_neg]
    exact dvd_sum (fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow q (hu i hi)) _)
  have hq' : 0 < q := by omega
  have hlt : |∑ i ∈ L, c i * q ^ e i| < q^(a+b) := by
    calc
      _ ≤ ∑ i ∈ L, |c i * q ^ e i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ L, |c i| * q ^ a := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_pos (pow_pos hq' (e i))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (hl i hi)) (abs_nonneg _)
      _ < _ := by
        rw [← sum_mul, pow_add, mul_comm (q^a)]
        exact mul_lt_mul_of_pos_right hc (pow_pos hq' a)
  have hz : (∑ i ∈ L, c i * q ^ e i) = 0 := by
    by_contra hn
    have hda : q^(a+b) ∣ |∑ i ∈ L, c i * q ^ e i| := by
      rcases le_total 0 (∑ i ∈ L, c i * q ^ e i) with h | h
      · rwa [abs_of_nonneg h]
      · rwa [abs_of_nonpos h, dvd_neg]
    exact hlt.not_ge (Int.le_of_dvd (abs_pos.mpr hn) hda)
  exact ⟨hz, by rwa [hz, zero_add] at hr⟩

/-- A Laurent value with integral coefficients, after clearing negative
powers by q^M. If its value y is integral, the terms of degree below M
can all be replaced by a single integer of no greater signed cost. -/
theorem integral_laurent_value {ι : Type*} (s : Finset ι) (c : ι → ℤ)
    (e : ι → ℕ) {q y : ℤ} (hq : 1 ≤ q) (M : ℕ)
    (he : y * q^M = ∑ i ∈ s, c i * q^(e i)) :
    ∃ carry : ℤ, y = carry + ∑ i ∈ s with M ≤ e i, c i * q^(e i-M) ∧
      |carry| + ∑ i ∈ s with M ≤ e i, |c i| ≤ ∑ i ∈ s, |c i| := by
  classical
  let L := s.filter (fun i => ¬ M ≤ e i)
  let U := s.filter (fun i => M ≤ e i)
  let z := ∑ i ∈ U, c i * q^(e i-M)
  have hz : z * q^M = ∑ i ∈ U, c i * q^(e i) := by
    unfold z
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_filter.mp hi).2]
  have hs : (y-z) * q^M = ∑ i ∈ L, c i * q^(e i) := by
    have hh := sum_filter_add_sum_filter_not s (fun i => M ≤ e i) (fun i => c i * q^(e i))
    rw [sub_mul, he, hz, ← hh, add_sub_cancel_left]
  refine ⟨y-z, (sub_add_cancel y z).symm, ?_⟩
  have hp : 0 < q := by omega
  have hb : |y-z| ≤ ∑ i ∈ L, |c i| := by
    apply le_of_mul_le_mul_right _ (pow_pos hp M)
    calc
      _ = |∑ i ∈ L, c i * q^(e i)| := by
        rw [← hs, abs_mul, abs_of_pos (pow_pos hp M)]
      _ ≤ ∑ i ∈ L, |c i * q^(e i)| := abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_pos (pow_pos hp _)]
        have hh : ¬ M ≤ e i := (mem_filter.mp hi).2
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (abs_nonneg _)
  rw [← sum_filter_add_sum_filter_not s (fun i => M ≤ e i) (fun i => |c i|), add_comm]
  exact add_le_add_right hb _

end MultiscaleTransport

#print axioms MultiscaleTransport.diagonal_fixed
#print axioms MultiscaleTransport.bins_deep
#print axioms MultiscaleTransport.pullback
#print axioms MultiscaleTransport.successive_nonzero
#print axioms MultiscaleTransport.label_cap
#print axioms MultiscaleTransport.denominator_cap
#print axioms MultiscaleTransport.squarefree_of_unit_derivative
#print axioms MultiscaleTransport.square_divides_coefficient
#print axioms MultiscaleTransport.removed_square
#print axioms MultiscaleTransport.cut_at_gap
#print axioms MultiscaleTransport.integral_laurent_value
