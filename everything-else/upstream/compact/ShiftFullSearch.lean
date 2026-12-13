import ShiftSearch

/-! No boundary points for rational exponents. Every prime of r+s
divides the integral weight but is coprime to r. -/
namespace ABCHeight.Shift

open Finset WeightedABC TwoNorms.Benchmark

theorem weight_full {r s : ℕ} (hs : 0 < s) :
    (weightSquare r s : ℝ) = W r s ^ 2 := by
  unfold weightSquare W J D
  rw [oddKernel_eq (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    Nat.radical_eq_prod_primeFactors]
  push_cast
  rfl

theorem test_full {p q r s : ℕ} (hq : 0 < q) (hs : 0 < s) (h : s < r) :
    test p q r s = true ↔ W r s < (r : ℝ) ^ (4 - (p : ℝ) / q) := by
  have hr : 0 < (r : ℝ) := by exact_mod_cast hs.trans h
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
    rw [weight_full hs, pow_mul]
  constructor
  · intro h
    have H : (weightSquare r s : ℝ)^q * (r : ℝ)^(2*p) < (r : ℝ)^(8*q) := by
      exact_mod_cast h
    rw [hw, ← he] at H
    exact lt_of_pow_lt_pow_left₀ (2*q) (by positivity)
      (lt_of_mul_lt_mul_right H (by positivity))
  · intro h
    have hw' : 0 ≤ W r s := by unfold W; positivity
    have H := mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ h hw' (by positivity : 2*q ≠ 0))
      (show 0 < (r : ℝ)^(2*p) by positivity)
    rw [he, ← hw] at H
    exact_mod_cast H

theorem separated {r s : ℕ} (hs : 0 < s) (h : s < r) (cop : r.Coprime s)
    (q a : ℕ) (hq : 0 < q) :
    ¬weightSquare r s ^ q ∣ r^a := by
  obtain ⟨l,hl,hadd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp (show r+s ≠ 1 by omega)
  have h₀ : 0 < r*s*(r-s)*(r+s) := by
    have hu := hs.trans h
    have ht := Nat.sub_pos_of_lt h
    positivity
  have hm := Nat.mem_primeFactors.mpr
    ⟨hl, dvd_mul_of_dvd_right hadd (r*s*(r-s)), h₀.ne'⟩
  have hj : l ∣ (r*s*(r-s)*(r+s)).primeFactors.prod id :=
    dvd_prod_of_mem id hm
  have hd : l ∣ weightSquare r s := dvd_mul_of_dvd_left
    (dvd_pow hj (by decide : (2:ℕ) ≠ 0)) _
  intro he
  have hr := hl.dvd_of_dvd_pow ((dvd_pow hd hq.ne').trans he)
  have ha : Nat.Coprime r (r+s) := Nat.coprime_self_add_right.mpr cop
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hl,hr,hadd⟩ ha

theorem no_equality {r s p q : ℕ} (hs : 0 < s) (h : s < r) (cop : r.Coprime s)
    (hq : 0 < q) : W r s ≠ (r:ℝ)^(4-(p:ℝ)/q) := by
  intro heq
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (hs.trans h)
  have hq' : 0 < (q:ℝ) := by positivity
  have hx : (weightSquare r s : ℝ)^q * (r:ℝ)^(2*p) = (r:ℝ)^(8*q) := by
    rw [weight_full hs, heq, ← pow_mul, ← Real.rpow_mul_natCast hr.le,
      ← Real.rpow_natCast (r:ℝ) (2*p), ← Real.rpow_add hr, ← Real.rpow_natCast (r:ℝ) (8*q)]
    congr 1
    push_cast
    field_simp
    ring
  exact separated hs h cop q (8*q) hq ⟨r^(2*p),by exact_mod_cast hx.symm⟩

def fullSearch (p q : ℕ) : Finset (ℕ × ℕ) :=
  let bound := 3 ^ ((tower (quarticIndex p q) + 7) / 8)
  ((range bound) ×ˢ (range bound)).filter
    (fun z => 0 < z.2 ∧ z.2 < z.1 ∧ z.1.Coprime z.2 ∧ test p q z.1 z.2 = true)

theorem full_exact {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (r s : ℕ) :
    (r,s) ∈ fullSearch p q ↔ 0 < s ∧ s < r ∧ r.Coprime s ∧
       W r s ≤ (r:ℝ)^(4-(p:ℝ)/q) := by
  simp only [fullSearch, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨_,hs,hr,cop,ht⟩
    exact ⟨hs,hr,cop,((test_full hq hs hr).mp ht).le⟩
  · rintro ⟨hs,hr,cop,he⟩
    have hx := full_region hp hq hs hr cop he
    have hb : r < 3 ^ ((tower (quarticIndex p q) + 7) / 8) := by
      apply lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _)
      rw [← pow_mul]
      exact hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3)
        (by omega))
    exact ⟨⟨hb,hr.trans hb⟩,hs,hr,cop,(test_full hq hs hr).mpr
      (lt_of_le_of_ne he (no_equality hs hr cop hq))⟩

#print axioms no_equality
#print axioms full_exact

end ABCHeight.Shift
