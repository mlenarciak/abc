import PellLucasPrime
import Mathlib.Data.Nat.Factorization.Induction

/-!
Squarefree factors at odd indices supported on the radicand. The
complementary index is arbitrary, so the bound also applies to the
supported part of a general odd index. See Note 84.
-/

namespace PellLucasSymbols

def layerProduct (d : ℕ) := d.factorization.prod (fun p a => p ^ (a * (a + 1)))

theorem layerProduct_mul {a b : ℕ} (hc : a.Coprime b) :
    layerProduct (a * b) = layerProduct a * layerProduct b := by
  unfold layerProduct
  rw [Nat.factorization_mul_of_coprime hc, ← Finsupp.prod_add_index_of_disjoint]
  exact hc.disjoint_primeFactors

theorem layerProduct_pow {p a : ℕ} (hp : p.Prime) :
    layerProduct (p ^ a) = p ^ (a * (a + 1)) := by
  simp [layerProduct, hp.factorization_pow, Finsupp.prod_single_index]

theorem layerProduct_ge_sq {d : ℕ} (hd : d ≠ 0) : d ^ 2 ≤ layerProduct d := by
  calc
    d ^ 2 = (d.factorization.prod (fun p a => p ^ a)) ^ 2 := by
      rw [Nat.prod_factorization_pow_eq_self hd]
    _ ≤ _ := by
      unfold layerProduct
      simp only [Finsupp.prod, ← Finset.prod_pow]
      apply Finset.prod_le_prod'
      intro p hp
      rw [← pow_mul]
      have h := (Nat.mem_primeFactors.mp hp).1.pos
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact Nat.pow_le_pow_right h (Nat.mul_le_mul_left _ (by omega))

variable (u : ℕ)

/-- All primes in d divide the initial radicand. -/
def Supported (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → p ∣ u ^ 2 + 1

/-- The factor d is removed with its full multiplicities. The other
odd-valuation primes are disjoint from the initial radicand. -/
theorem supported_index {d : ℕ} (ho : Odd d) (hs : Supported u d) :
    ∃ c z : ℕ, Squarefree c ∧ S u d = d * (c * z ^ 2) ∧ c.Coprime (u ^ 2 + 1) ∧
      layerProduct d ≤ c := by
  induction d using Nat.recOnPosPrimePosCoprime generalizing u with
  | prime_pow p a hp ha =>
    have hd := dvd_pow_self p ha.ne'
    rw [layerProduct_pow hp]
    exact prime_power_kernel u hp (ho.of_dvd_nat hd) (hs p hp hd) a
  | zero => simp at ho
  | one => exact ⟨1, 1, by simp [layerProduct]⟩
  | coprime a b _ _ hab ia ib =>
    obtain ⟨oa, ob⟩ := Nat.odd_mul.mp ho
    have sa : Supported u a := fun p hp hd => hs p hp (dvd_mul_of_dvd_left hd _)
    have sb : Supported (tracePart u a) b := by
      intro p hp hd
      rw [norm_odd u oa]
      exact dvd_mul_of_dvd_left (hs p hp (dvd_mul_of_dvd_right hd _)) _
    obtain ⟨c, z, hc, he, hco, hl⟩ := ia u oa sa
    obtain ⟨d, y, hd, he', hdco, hl'⟩ := ib _ ob sb
    rw [norm_odd u oa] at hdco
    have hcS : c ∣ S u a := he.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hcd : c.Coprime d :=
      (hdco.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow hcS (by decide : 2 ≠ 0)) _)).symm
    refine ⟨c * d, z * y, (Nat.squarefree_mul hcd).mpr ⟨hc, hd⟩, ?_,
      hco.mul_left (hdco.of_dvd_right (dvd_mul_right _ _)), ?_⟩
    · rw [S_composition u oa, he, he']
      ring
    · rw [layerProduct_mul hab]
      exact Nat.mul_le_mul hl hl'

/-- The multiplier d can be appended to any odd index, even if the
starting index and d are not coprime. -/
theorem supported_multiplier {d h : ℕ} (ho : Odd d) (hs : Supported u d) (hh : Odd h) :
    ∃ c z : ℕ, Squarefree c ∧ S u (h * d) = S u h * (d * (c * z ^ 2)) ∧
      c.Coprime ((u ^ 2 + 1) * S u h ^ 2) ∧ layerProduct d ≤ c := by
  have hs' : Supported (tracePart u h) d := by
    intro p hp hd
    rw [norm_odd u hh]
    exact dvd_mul_of_dvd_left (hs p hp hd) _
  obtain ⟨c, z, hc, he, hco, hl⟩ := supported_index _ ho hs'
  rw [norm_odd u hh] at hco
  exact ⟨c, z, hc, by rw [S_composition u hh, he], hco, hl⟩

def outsideSet (n : ℕ) := (S u n).primeFactors.filter
  (fun q => ¬q ∣ u ^ 2 + 1 ∧ Odd ((S u n).factorization q))

def outsideProduct (n : ℕ) := ∏ q ∈ outsideSet u n, q

private theorem mem_outside {q n : ℕ} (hn : Odd n) :
    q ∈ outsideSet u n ↔ q.Prime ∧ ¬q ∣ u ^ 2 + 1 ∧ Odd ((S u n).factorization q) := by
  rw [outsideSet, Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
  rintro ⟨hp, hd, he⟩
  have hq : q ∣ S u n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at he
    simp at he
  exact ⟨⟨hp, hq, (S_odd u hn).pos.ne'⟩, hd, he⟩

private theorem outside_union {d h c z : ℕ} (ho : Odd d) (hs : Supported u d) (hh : Odd h)
    (hc : Squarefree c) (he : S u (h * d) = S u h * (d * (c * z ^ 2)))
    (hco : c.Coprime ((u ^ 2 + 1) * S u h ^ 2)) :
    outsideSet u (h * d) = outsideSet u h ∪ c.primeFactors ∧
    Disjoint (outsideSet u h) c.primeFactors := by
  have hzero := (S_odd u (hh.mul ho)).pos.ne'
  rw [he] at hzero
  have hdz := right_ne_zero_of_mul hzero
  have hcz := right_ne_zero_of_mul hdz
  have hc0 := left_ne_zero_of_mul hcz
  have hz0 := right_ne_zero_of_mul hcz
  have hv : ∀ q : ℕ, q.Prime → ¬ q ∣ u ^ 2 + 1 →
      (Odd ((S u (h * d)).factorization q) ↔
       Odd ((S u h).factorization q + c.factorization q)) := by
    intro q hp hqn
    have hqd : ¬q ∣ d := fun h => hqn (hs q hp h)
    rw [he, Nat.factorization_mul (S_odd u hh).pos.ne' hdz,
      Nat.factorization_mul ho.pos.ne' hcz, Nat.factorization_mul hc0 hz0,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hqd]
    simp only [Nat.odd_iff]
    omega
  have hoff : ∀ q ∈ c.primeFactors, ¬q ∣ u ^ 2 + 1 ∧ ¬q ∣ S u h := by
    intro q hq
    have ⟨hp, hqc, _⟩ := Nat.mem_primeFactors.mp hq
    have hm := Nat.not_coprime_of_dvd_of_dvd (n := (u ^ 2 + 1) * S u h ^ 2) hp.one_lt hqc
    exact ⟨fun h => hm (dvd_mul_of_dvd_left h _) hco, fun h =>
      hm (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _) hco⟩
  constructor
  · ext q
    rw [mem_outside u (hh.mul ho), Finset.mem_union, mem_outside u hh]
    by_cases hq : q ∈ c.primeFactors
    · obtain ⟨hp, hqc, _⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨hqn, hqh⟩ := hoff q hq
      rw [hv q hp hqn, Nat.factorization_eq_zero_of_not_dvd hqh,
        Nat.factorization_eq_one_of_squarefree hc hp hqc]
      simp [hp, hqn, hq]
    · simp only [hq, or_false]
      refine and_congr_right (fun hp => and_congr_right (fun hqn => ?_))
      have hqc : ¬q ∣ c := fun hd => hq (Nat.mem_primeFactors.mpr ⟨hp, hd, hc0⟩)
      rw [hv q hp hqn, Nat.factorization_eq_zero_of_not_dvd hqc, add_zero]
  · apply Finset.disjoint_left.mpr
    intro q hhq hcq
    exact (hoff q hcq).2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hhq).1)

/-- Exterior squarefree factors multiply exactly. In particular
the lower bound carries the full previous outside product. -/
theorem outside_multiplier {d h : ℕ} (ho : Odd d) (hs : Supported u d) (hh : Odd h) :
    ∃ c : ℕ, Squarefree c ∧ c.Coprime ((u ^ 2 + 1) * S u h ^ 2) ∧
      layerProduct d ≤ c ∧ outsideProduct u (h * d) = outsideProduct u h * c := by
  obtain ⟨c, z, hc, he, hco, hl⟩ := supported_multiplier u ho hs hh
  obtain ⟨hu, hdis⟩ := outside_union u ho hs hh hc he hco
  refine ⟨c, hc, hco, hl, ?_⟩
  unfold outsideProduct
  rw [hu, Finset.prod_union hdis, Nat.prod_primeFactors_of_squarefree hc]

theorem outside_bound {d h : ℕ} (ho : Odd d) (hs : Supported u d) (hh : Odd h) :
    outsideProduct u h * layerProduct d ≤ outsideProduct u (h * d) := by
  obtain ⟨c, _, _, hl, he⟩ := outside_multiplier u ho hs hh
  rw [he]
  exact Nat.mul_le_mul_left _ hl

theorem outside_supported {d : ℕ} (ho : Odd d) (hs : Supported u d) :
    d ^ 2 ≤ layerProduct d ∧ layerProduct d ≤ outsideProduct u d := by
  refine ⟨layerProduct_ge_sq ho.pos.ne', ?_⟩
  simpa [outsideProduct, outsideSet] using outside_bound u ho hs (show Odd 1 by decide)

end PellLucasSymbols

#print axioms PellLucasSymbols.layerProduct_ge_sq
#print axioms PellLucasSymbols.supported_index
#print axioms PellLucasSymbols.supported_multiplier
#print axioms PellLucasSymbols.outside_multiplier
#print axioms PellLucasSymbols.outside_bound
#print axioms PellLucasSymbols.outside_supported
