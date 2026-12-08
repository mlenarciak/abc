import Mathlib.Tactic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rebalanced all-height counting dichotomy and four-triple addition embeddings

Upgrades Round 135's symmetric `T^(3/5)` cutoff (`CountBudget.lean`) to an asymmetric
rebalanced dichotomy `A ≤ T^c * E ∨ N ≤ T^c * E^(-(1 - θ)/θ)` and proves that each of the four
3-of-4 subsets of the marks `r, s, (r-s)/2, (r+s)/2` embeds injectively into an ordered
primitive positive addition `u + v = w` with `rad(u v w) ≤ 2 * (product of its three mark radicals)`
(so the minimizing subset realizing `A` has `rad(u v w) ≤ 2 A`).
-/

namespace RebalancedGlobalCount

open UniqueFactorizationMonoid

/-- Asymmetric natural-number product bound at the sharp weight `λ = 1/2`:
`A^7 * N^3 ≤ (J^2 * D)^3`. -/
theorem product_bound_half {A N J D : ℕ} (hA : A ^ 4 ≤ J ^ 3) (hN : N ^ 4 ≤ J * D ^ 4) :
    A ^ 7 * N ^ 3 ≤ (J ^ 2 * D) ^ 3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    (A ^ 7 * N ^ 3) ^ 4 = (A ^ 4) ^ 7 * (N ^ 4) ^ 3 := by ring
    _ ≤ (J ^ 3) ^ 7 * (J * D ^ 4) ^ 3 := by gcongr
    _ = ((J ^ 2 * D) ^ 3) ^ 4 := by ring

/-- Asymmetric rebalanced dichotomy for general `0 < λ ≤ 1/2`:
for any rebalancing factor `E > 0`, every pair satisfying `J * D^λ ≤ T` has either
`A ≤ T^c * E` or `N ≤ T^c * E^(-(1 - θ)/θ)`, where `c = 3 / (4 + 2 λ)` and `θ = c * λ`. -/
theorem rebalanced_dichotomy {A N J D T E lam : ℝ}
    (hA0 : 0 < A) (hN0 : 0 < N) (hJ0 : 0 < J) (hD0 : 0 < D)
    (hT0 : 0 < T) (hE0 : 0 < E) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hA : A ^ (4 : ℝ) ≤ J ^ (3 : ℝ)) (hN : N ^ (4 : ℝ) ≤ J * D ^ (4 : ℝ))
    (hT : J * D ^ lam ≤ T) :
    let c := 3 / (4 + 2 * lam)
    let θ := c * lam
    A ≤ T ^ c * E ∨ N ≤ T ^ c * E ^ (-((1 - θ) / θ)) := by
  intro c θ
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hden : 0 < 4 + 2 * lam := by linarith
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have h1mθ : 0 < 1 - θ := by
    dsimp [θ, c]
    have : 3 * lam < 4 + 2 * lam := by linarith
    rw [sub_pos, div_mul_eq_mul_div, div_lt_one hden]
    linarith
  -- Step 1: lower bound on (1-θ) log A + θ log N > c * log T
  have hlog1 : c * Real.log T + Real.log E < Real.log A := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_mul (by positivity) hE0.ne', Real.log_rpow hT0] at this
  have hlog2 : c * Real.log T - ((1 - θ) / θ) * Real.log E < Real.log N := by
    have := Real.log_lt_log (by positivity) h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hT0, Real.log_rpow hE0] at this
    linarith
  have hcomb_lo : c * Real.log T < (1 - θ) * Real.log A + θ * Real.log N := by
    have p1 := mul_lt_mul_of_pos_left hlog1 h1mθ
    have p2 := mul_lt_mul_of_pos_left hlog2 hθ0
    have hsum : (1 - θ) * (c * Real.log T + Real.log E) +
        θ * (c * Real.log T - ((1 - θ) / θ) * Real.log E) = c * Real.log T := by
      field_simp [hθ0.ne']; ring
    linarith
  -- Step 2: upper bound on (1-θ) log A + θ log N ≤ c * log T
  have hlogA : 4 * Real.log A ≤ 3 * Real.log J := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_rpow hA0, Real.log_rpow hJ0] at this
  have hlogN : 4 * Real.log N ≤ Real.log J + 4 * Real.log D := by
    have := Real.log_le_log (by positivity) hN
    rwa [Real.log_rpow hN0, Real.log_mul hJ0.ne' (by positivity), Real.log_rpow hD0] at this
  have hlogT : Real.log J + lam * Real.log D ≤ Real.log T := by
    have := Real.log_le_log (by positivity) hT
    rwa [Real.log_mul hJ0.ne' (by positivity), Real.log_rpow hD0] at this
  have hcomb_hi : (1 - θ) * Real.log A + θ * Real.log N ≤ c * Real.log T := by
    have q1 := mul_le_mul_of_nonneg_left hlogA (le_of_lt h1mθ)
    have q2 := mul_le_mul_of_nonneg_left hlogN (le_of_lt hθ0)
    have q3 := mul_le_mul_of_nonneg_left hlogT (le_of_lt hc0)
    have hcoeff : (1 - θ) * (3 * Real.log J) + θ * (Real.log J + 4 * Real.log D) =
        4 * (c * (Real.log J + lam * Real.log D)) := by
      dsimp [θ, c]; field_simp [hden.ne']; ring
    linarith
  linarith

/-- Helper: `rad(m * n) ≤ rad(m) * rad(n)` for positive naturals. -/
private lemma radical_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    radical (m * n) ≤ radical m * radical n := by
  apply Nat.le_of_dvd (mul_pos (Nat.radical_pos m) (Nat.radical_pos n))
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors]
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  rw [← Finset.prod_union_inter]
  exact dvd_mul_right _ _

/-- All four 3-of-4 subsets of the marks `L1 = r, L2 = s, L3 = (r-s)/2, L4 = (r+s)/2`
give coprime positive additions `u + v = w` with radical `≤ 2 * (product of the 3 mark radicals)`
from which `(r, s)` is uniquely determined. -/
theorem four_triple_primitive_additions {r s : ℕ}
    (hs : 0 < s) (hrs : s < r) (hcop : r.Coprime s) (hr_odd : Odd r) (hs_odd : Odd s) :
    let L3 := (r - s) / 2
    let L4 := (r + s) / 2
    -- Triple 1: {r, s, L3} -> s + (r - s) = r
    (0 < s ∧ 0 < r - s ∧ s.Coprime (r - s) ∧ s + (r - s) = r ∧
      radical (s * (r - s) * r) ≤ 2 * (radical r * radical s * radical L3)) ∧
    -- Triple 2: {r, s, L4} -> s + r = r + s
    (0 < s ∧ 0 < r ∧ s.Coprime r ∧ s + r = r + s ∧
      radical (s * r * (r + s)) ≤ 2 * (radical r * radical s * radical L4)) ∧
    -- Triple 3: {r, L3, L4} -> L3 + L4 = r
    (0 < L3 ∧ 0 < L4 ∧ L3.Coprime L4 ∧ L3 + L4 = r ∧
      radical (L3 * L4 * r) ≤ radical r * radical L3 * radical L4) ∧
    -- Triple 4: {s, L3, L4} -> s + L3 = L4
    (0 < s ∧ 0 < L3 ∧ s.Coprime L3 ∧ s + L3 = L4 ∧
      radical (s * L3 * L4) ≤ radical s * radical L3 * radical L4) := by
  intro L3 L4
  rcases hr_odd with ⟨a, rfl⟩
  rcases hs_odd with ⟨b, rfl⟩
  have hba : b < a := by omega
  have hL3 : L3 = a - b := by dsimp [L3]; omega
  have hL4 : L4 = a + b + 1 := by dsimp [L4]; omega
  have hr_pos : 0 < 2 * a + 1 := by omega
  have hs_pos : 0 < 2 * b + 1 := by omega
  have hL3_pos : 0 < L3 := by omega
  have hL4_pos : 0 < L4 := by omega
  have hsub_eq : 2 * a + 1 - (2 * b + 1) = 2 * L3 := by omega
  have hadd_eq : 2 * a + 1 + (2 * b + 1) = 2 * L4 := by omega
  have hcop_sr : (2 * b + 1).Coprime (2 * a + 1) := hcop.symm
  have hcop_s_sub : (2 * b + 1).Coprime (2 * a + 1 - (2 * b + 1)) := by
    have h1 : (2 * b + 1).Coprime ((2 * a + 1 - (2 * b + 1)) + (2 * b + 1)) := by
      rwa [Nat.sub_add_cancel hrs.le]
    exact (Nat.coprime_add_self_right.mp h1)
  have hcop_s_L3 : (2 * b + 1).Coprime L3 := by
    rw [hsub_eq] at hcop_s_sub
    exact hcop_s_sub.coprime_mul_left_right
  have hcop_L3_L4 : L3.Coprime L4 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd L3 L4
    have hg3 : g ∣ L3 := Nat.gcd_dvd_left L3 L4
    have hg4 : g ∣ L4 := Nat.gcd_dvd_right L3 L4
    have hgr : g ∣ 2 * a + 1 := by
      have : 2 * a + 1 = L3 + L4 := by omega
      rw [this]; exact dvd_add hg3 hg4
    have hgs : g ∣ 2 * b + 1 := by
      have : 2 * b + 1 = L4 - L3 := by omega
      rw [this]; exact Nat.dvd_sub hg4 hg3
    have hgd : g ∣ Nat.gcd (2 * a + 1) (2 * b + 1) := Nat.dvd_gcd hgr hgs
    rw [hcop.gcd_eq_one] at hgd
    exact Nat.dvd_one.mp hgd
  have hrad2 : radical 2 = 2 := by
    rw [Nat.radical_eq_prod_primeFactors]
    have : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors Nat.prime_two
    rw [this, Finset.prod_singleton]
  refine ⟨⟨hs_pos, by omega, hcop_s_sub, by omega, ?_⟩,
          ⟨hs_pos, hr_pos, hcop_sr, by omega, ?_⟩,
          ⟨hL3_pos, hL4_pos, hcop_L3_L4, by omega, ?_⟩,
          ⟨hs_pos, hL3_pos, hcop_s_L3, by omega, ?_⟩⟩
  · -- rad(s * (2*L3) * r) ≤ 2 * rad(r) * rad(s) * rad(L3)
    rw [hsub_eq]
    have hrew : (2 * b + 1) * (2 * L3) * (2 * a + 1) =
        2 * ((2 * a + 1) * ((2 * b + 1) * L3)) := by ring
    rw [hrew]
    calc radical (2 * ((2 * a + 1) * ((2 * b + 1) * L3)))
        ≤ radical 2 * radical ((2 * a + 1) * ((2 * b + 1) * L3)) :=
          radical_mul_le (by decide) (by positivity)
      _ ≤ 2 * (radical (2 * a + 1) * radical ((2 * b + 1) * L3)) := by
          rw [hrad2]; gcongr; exact radical_mul_le hr_pos (by positivity)
      _ ≤ 2 * (radical (2 * a + 1) * (radical (2 * b + 1) * radical L3)) := by
          gcongr; exact radical_mul_le hs_pos hL3_pos
      _ = 2 * (radical (2 * a + 1) * radical (2 * b + 1) * radical L3) := by ring
  · -- rad(s * r * (2*L4)) ≤ 2 * rad(r) * rad(s) * rad(L4)
    rw [hadd_eq]
    have hrew : (2 * b + 1) * (2 * a + 1) * (2 * L4) =
        2 * ((2 * a + 1) * ((2 * b + 1) * L4)) := by ring
    rw [hrew]
    calc radical (2 * ((2 * a + 1) * ((2 * b + 1) * L4)))
        ≤ radical 2 * radical ((2 * a + 1) * ((2 * b + 1) * L4)) :=
          radical_mul_le (by decide) (by positivity)
      _ ≤ 2 * (radical (2 * a + 1) * radical ((2 * b + 1) * L4)) := by
          rw [hrad2]; gcongr; exact radical_mul_le hr_pos (by positivity)
      _ ≤ 2 * (radical (2 * a + 1) * (radical (2 * b + 1) * radical L4)) := by
          gcongr; exact radical_mul_le hs_pos hL4_pos
      _ = 2 * (radical (2 * a + 1) * radical (2 * b + 1) * radical L4) := by ring
  · -- rad(L3 * L4 * r) ≤ rad(r) * rad(L3) * rad(L4)
    have hrew : L3 * L4 * (2 * a + 1) = (2 * a + 1) * (L3 * L4) := by ring
    rw [hrew]
    calc radical ((2 * a + 1) * (L3 * L4))
        ≤ radical (2 * a + 1) * radical (L3 * L4) := radical_mul_le hr_pos (by positivity)
      _ ≤ radical (2 * a + 1) * (radical L3 * radical L4) := by
          gcongr; exact radical_mul_le hL3_pos hL4_pos
      _ = radical (2 * a + 1) * radical L3 * radical L4 := by ring
  · -- rad(s * L3 * L4) ≤ rad(s) * rad(L3) * rad(L4)
    have hrew : (2 * b + 1) * L3 * L4 = (2 * b + 1) * (L3 * L4) := by ring
    rw [hrew]
    calc radical ((2 * b + 1) * (L3 * L4))
        ≤ radical (2 * b + 1) * radical (L3 * L4) := radical_mul_le hs_pos (by positivity)
      _ ≤ radical (2 * b + 1) * (radical L3 * radical L4) := by
          gcongr; exact radical_mul_le hL3_pos hL4_pos
      _ = radical (2 * b + 1) * radical L3 * radical L4 := by ring

#print axioms product_bound_half
#print axioms rebalanced_dichotomy
#print axioms four_triple_primitive_additions

end RebalancedGlobalCount
