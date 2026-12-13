import WeightedEffective

/-!
Integer arithmetic for testing a rational exponent. The test is usable
separately from the (very large) certified search bound.
-/
namespace WeightedABC
open Finset TwoNorms.Benchmark

def oddKernel (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.primeFactorsList.count p % 2)

theorem oddKernel_eq {n : ℕ} (hn : 0 < n) :
    oddKernel n = FreshFactor.sf n := by
  obtain ⟨z, hz, _⟩ := TriangleKernel.representation n
  have hd : FreshFactor.sf n ∣ n := ⟨z^2, by rw [mul_comm]; exact hz.symm⟩
  have hpos : FreshFactor.sf n ≠ 0 := by
    intro he
    rw [he, mul_zero] at hz
    omega
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ (FreshFactor.sf n).factorization p := by
      unfold oddKernel
      apply prod_congr rfl
      intro p _
      rw [Nat.primeFactorsList_count_eq, TriangleKernel.parity hn]
    _ = ∏ p ∈ (FreshFactor.sf n).primeFactors, p ^ (FreshFactor.sf n).factorization p := by
      symm
      apply prod_subset (Nat.primeFactors_mono hd hn.ne')
      intro p _ hp
      have hh : (FreshFactor.sf n).factorization p = 0 := by
        by_contra ht
        exact hp (Finsupp.mem_support_iff.mpr ht)
      rw [hh, pow_zero]
    _ = _ := (Nat.prod_primeFactors_pow_factorization hpos).symm

def weightSquare (r s : ℕ) : ℕ :=
  ((r*s*(r-s)*(r+s)).primeFactors.prod id)^2 * oddKernel (r^4+s^4)

theorem weightSquare_eq {r s : ℕ} (ha : Allowed r s) :
    (weightSquare r s : ℝ) = W r s ^ 2 := by
  have hs := ha.1
  unfold weightSquare W J D
  rw [oddKernel_eq (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    Nat.radical_eq_prod_primeFactors]
  push_cast
  rfl

/-- No floating-point powers or comparisons. -/
def test (p q r s : ℕ) : Bool :=
  decide (weightSquare r s ^ q * r^(2*p) < r^(8*q))

theorem test_iff {p q r s : ℕ} (hq : 0 < q) (ha : Allowed r s) :
    test p q r s = true ↔ W r s < (r : ℝ) ^ (4 - (p : ℝ) / q) := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast ha.1.trans ha.2.1
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : ((r : ℝ) ^ (4 - (p : ℝ) / q)) ^ (2*q) * (r : ℝ)^(2*p) =
      (r : ℝ)^(8*q) := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_natCast (r : ℝ) (2*p),
      ← Real.rpow_add hr, ← Real.rpow_natCast (r : ℝ) (8*q)]
    congr 1
    push_cast
    field_simp
    ring
  unfold test
  rw [decide_eq_true_eq]
  have hw : (weightSquare r s : ℝ) ^ q = W r s ^ (2*q) := by
    rw [weightSquare_eq ha, pow_mul]
  constructor
  · intro h
    have H : (weightSquare r s : ℝ)^q * (r : ℝ)^(2*p) < (r : ℝ)^(8*q) := by
      exact_mod_cast h
    rw [hw, ← he] at H
    exact lt_of_pow_lt_pow_left₀ (2*q) (by positivity)
      (lt_of_mul_lt_mul_right H (by positivity))
  · intro h
    have hw' := weight_pos ha
    have H := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ h hw'.le (by positivity : 2*q ≠ 0))
      (show 0 < (r : ℝ)^(2*p) by positivity)
    rw [he, ← hw] at H
    exact_mod_cast H

def admissible (r s : ℕ) : Bool :=
  decide (0 < s ∧ s < r ∧ r.Coprime s ∧ r % 2 = 1 ∧ s % 2 = 1 ∧ ¬3 ∣ r ∧ ¬3 ∣ s)

theorem admissible_iff (r s : ℕ) : admissible r s = true ↔ Allowed r s := by
  simp only [admissible, decide_eq_true_eq, Allowed, Nat.odd_iff]

def searchUpTo (p q bound : ℕ) : Finset (ℕ × ℕ) :=
  ((range bound) ×ˢ (range bound)).filter
    (fun z => admissible z.1 z.2 && test p q z.1 z.2)

theorem searchUpTo_spec {p q bound r s : ℕ} (hq : 0 < q) :
    (r, s) ∈ searchUpTo p q bound ↔
      r < bound ∧ Allowed r s ∧ W r s < (r : ℝ) ^ (4 - (p : ℝ) / q) := by
  simp only [searchUpTo, mem_filter, mem_product, mem_range, Bool.and_eq_true, admissible_iff]
  exact ⟨fun ⟨⟨hr, _⟩, ha, ht⟩ => ⟨hr, ha, (test_iff hq ha).mp ht⟩,
    fun ⟨hr, ha, ht⟩ => ⟨⟨hr, ha.2.1.trans hr⟩, ha, (test_iff hq ha).mpr ht⟩⟩

def rationalIndex (p q : ℕ) : ℕ := max 128001 ((512000*q-1)/p+1)

def allExceptions (p q : ℕ) : Finset (ℕ × ℕ) :=
  searchUpTo p q (3 ^ ((tower (rationalIndex p q) + 7) / 8))

theorem search_exact (hlog : LogRadicalBound) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (r s : ℕ) : (r, s) ∈ allExceptions p q ↔
      Allowed r s ∧ W r s < (r : ℝ) ^ (4 - (p : ℝ) / q) := by
  let m := rationalIndex p q
  have hm : 128000 < m := by unfold m rationalIndex; omega
  have hn : 512000 * q ≤ m*p := by
    have h : (512000*q-1)/p < m := by unfold m rationalIndex; omega
    have := (Nat.div_lt_iff_lt_mul hp).mp h
    omega
  have he : (512000 : ℝ) ≤ (p : ℝ) / q * m := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (p:ℝ)]
    exact_mod_cast hn
  rw [allExceptions, searchUpTo_spec hq]
  refine ⟨fun h => h.2, fun ⟨ha, hexc⟩ => ⟨?_, ha, hexc⟩⟩
  have H := effective_region hlog ha hm he hexc.le
  apply lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _)
  rw [← pow_mul]
  exact H.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3)
    (by change tower m ≤ (tower m + 7) / 8 * 8; omega))

#print axioms weightSquare_eq
#print axioms test_iff
#print axioms search_exact

end WeightedABC
