import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Homogeneous determinant rows for cubic traces

This file proves the exact row expansion and finite-place divisibility used in
the determinant in "Heights, fractional ideals and cubic traces", Section 2.
In the ring at a prime over the modulus, common residues may be nonunits.
The expansion and the congruence work in every commutative ring.
-/

namespace HomogeneousTraceRows

open Finset

variable {R : Type*} [CommRing R]

private theorem expandTo {n M : ℕ} (h : n ≤ M) (x y : R) :
    (x + y) ^ n =
      ∑ i : Fin (M + 1), x ^ (i : ℕ) * y ^ (n - (i : ℕ)) * (n.choose i : R) := by
  rw [add_pow, Fin.sum_univ_eq_sum_range
    (fun i => x ^ i * y ^ (n - i) * (n.choose i : R))]
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro i _ hi
  rw [mem_range] at hi
  have hh : n < i := by omega
  rw [Nat.choose_eq_zero_of_lt hh, Nat.cast_zero, mul_zero]

private theorem expandCoord {y K : ℕ} (h : y ≤ K) (b : ℕ) (u t : R) :
    (y.choose b : R) * u ^ (y - b) =
      ∑ j : Fin (K + 1), (y.choose (b + j.val) : R) *
        ((b + j.val).choose b : R) * (u - t) ^ j.val * t ^ (y - (b + j.val)) := by
  have hpow := expandTo (n := y - b) (M := K) (by omega) (u - t) t
  rw [sub_add_cancel] at hpow
  rw [hpow, mul_sum]
  apply sum_congr rfl
  intro j _
  have hx := Nat.choose_mul (n := y) (k := b + j.val) (s := b) (by omega)
  rw [Nat.add_sub_cancel_left] at hx
  rw [← Nat.cast_mul, hx, Nat.cast_mul, Nat.sub_sub]
  ring

variable {ι : Type*} [Fintype ι]

private theorem combine (K : ℕ) {y : ι → ℕ} (h : (∑ i, y i) ≤ K) (t : R) (b : ι → ℕ)
    (j : ι → Fin (K + 1)) (u : ι → R) :
    t ^ (K - ∑ i, y i) *
      (∏ i, (Nat.choose (y i) (b i + (j i).val) : R) *
        ((b i + (j i).val).choose (b i) : R) * (u i - t) ^ (j i).val *
        t ^ (y i - (b i + (j i).val))) =
    t ^ (K - ∑ i, (b i + (j i).val)) *
      (∏ i, (Nat.choose (y i) (b i + (j i).val) : R) *
        ((b i + (j i).val).choose (b i) : R) * (u i - t) ^ (j i).val) := by
  rw [prod_mul_distrib]
  by_cases he : ∀ i, b i + (j i).val ≤ y i
  · rw [prod_pow_eq_pow_sum, sum_tsub_distrib _ (fun i _ => he i)]
    have hk := sum_le_sum (s := (univ : Finset ι)) (fun i _ => he i)
    rw [mul_left_comm, ← pow_add,
        show K - (∑ i, y i) + ((∑ i, y i) - ∑ i, (b i + (j i).val)) =
          K - ∑ i, (b i + (j i).val) by omega, mul_comm]
  · have hf : ∃ i, y i < b i + (j i).val := by
      exact Classical.byContradiction fun hg => he fun i => Nat.le_of_not_gt fun hi => hg ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hf
    rw [prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero,
      zero_mul, zero_mul]), zero_mul, mul_zero, mul_zero]

/-- Index the Newton rows by the first coordinate and increments from the lower
    multi-index. These ranges can be chosen uniformly over a whole grid. -/
abbrev Index (ι : Type*) (M K : ℕ) := Fin (M + 1) × (ι → Fin (K + 1))

/-- The homogeneous row entry, with no division by a coordinate. -/
def entry (z t : R) (u : ι → R) (n K : ℕ) (y b : ι → ℕ) : R :=
  z ^ n * (t ^ (K - ∑ i, y i) *
    ∏ i, ((y i).choose (b i) : R) * u i ^ (y i - b i))

variable {M K : ℕ}

/-- The binomial part depends on the column (n,y). -/
def basis (n : ℕ) (y b : ι → ℕ) (j : Index ι M K) : R :=
  (n.choose j.1.val : R) * ∏ i, ((y i).choose (b i + (j.2 i).val) : R)

/-- The coefficient of a binomial row is independent of the column. -/
def coeff (z t : R) (u : ι → R) (b : ι → ℕ) (j : Index ι M K) : R :=
  (t ^ (K - ∑ i, (b i + (j.2 i).val)) *
      ∏ i, ((b i + (j.2 i).val).choose (b i) : R)) *
    ((z - 1) ^ j.1.val * ∏ i, (u i - t) ^ (j.2 i).val)

/-- The integer weight before subtracting low rows. -/
def weight (q : ℕ) (b : ι → ℕ) (j : Index ι M K) : ℕ :=
  q * j.1.val + ∑ i, (b i + (j.2 i).val)

/-- The complete homogeneous Newton expansion on every column. -/
theorem entry_eq_sum [DecidableEq ι] (z t : R) (u : ι → R) {n : ℕ} (y b : ι → ℕ)
    (hn : n ≤ M) (hy : (∑ i, y i) ≤ K) :
    entry z t u n K y b =
      ∑ j : Index ι M K, basis n y b j * coeff z t u b j := by
  have hc : ∀ i, y i ≤ K := fun i =>
    (single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hy
  have hpow := expandTo hn (z - 1) 1
  rw [sub_add_cancel] at hpow
  unfold entry
  rw [hpow]
  simp_rw [expandCoord (hc _) (b _) (u _) t]
  rw [Fintype.prod_sum, mul_sum, sum_mul, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [combine K hy t b j u]
  simp only [one_pow, basis, coeff, prod_mul_distrib]
  ring

/-- All terms of weight at least D have coefficients in I^(D−|b|). -/
theorem high_coeff_mem (I : Ideal R) {z t : R} {u : ι → R} {q D : ℕ}
    (b : ι → ℕ) (j : Index ι M K)
    (hz : z - 1 ∈ I ^ q) (hu : ∀ i, u i - t ∈ I) (hw : D ≤ weight q b j) :
    coeff z t u b j ∈ I ^ (D - ∑ i, b i) := by
  have h1 := Ideal.pow_mem_pow hz j.1.val
  rw [← pow_mul] at h1
  have h2 := Ideal.prod_mem_prod (s := (univ : Finset ι))
    (I := fun i => I ^ (j.2 i).val) (x := fun i => (u i - t) ^ (j.2 i).val)
    (fun i _ => Ideal.pow_mem_pow (hu i) _)
  rw [prod_pow_eq_pow_sum] at h2
  have h3 := Ideal.mul_mem_mul h1 h2
  rw [← pow_add] at h3
  unfold weight at hw
  rw [sum_add_distrib] at hw
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) h3)

/-- Subtracting the same low rows on every column clears the required power of
    the ideal. No unit hypothesis on t or u is needed. -/
theorem subtract_low_mem [DecidableEq ι] (I : Ideal R) {z t : R} {u : ι → R}
    {n q : ℕ} (D : ℕ) (y b : ι → ℕ) (hn : n ≤ M) (hy : (∑ i, y i) ≤ K)
    (hz : z - 1 ∈ I ^ q) (hu : ∀ i, u i - t ∈ I) :
    entry z t u n K y b -
      (∑ j : Index ι M K with weight q b j < D, basis n y b j * coeff z t u b j)
      ∈ I ^ (D - ∑ i, b i) := by
  rw [entry_eq_sum z t u y b hn hy, ← sum_filter_add_sum_filter_not
    univ (fun j : Index ι M K => weight q b j < D), add_sub_cancel_left]
  apply Submodule.sum_mem
  intro j hj
  exact Ideal.mul_mem_left _ _ (high_coeff_mem I b j hz hu
    (Nat.le_of_not_gt (mem_filter.mp hj).2))

end HomogeneousTraceRows
