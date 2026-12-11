import PellLucasAllOdd

/-!
Unconditional tests for a portion of any odd index. These require no
quartic equation theorem. The untested complementary factor and the
initial radicand may both vary. See Note 85.
-/

namespace PellLucasSymbols
open scoped NumberTheorySymbols
open Torus

variable (u : ℕ)

private theorem small_coefficients :
    x u 8 8 = 1 ∧ y u 8 8 = 0 ∧
    (Odd u → y u 8 3 = 5 ∧ y u 8 5 = 5) := by
  let v : ZMod 8 := u
  have hc : c u 8 = v ^ 2 + 1 := rfl
  have h1x : x u 8 1 = v := by simp [v, x]
  have h1y : y u 8 1 = 1 := by simp [y]
  have h2x : x u 8 2 = 2*v^2 + 1 := by
    rw [show 2=1+1 by rfl, x_add, h1x, h1y, hc]
    ring
  have h2y : y u 8 2 = 2*v := by
    rw [show 2=1+1 by rfl, y_add, h1x, h1y]
    ring
  have h4x : x u 8 4 = 1 := by
    rw [show 4=2+2 by rfl, x_add, h2x, h2y, hc]
    exact (by decide : ∀ t : ZMod 8,
      (2*t^2+1)*(2*t^2+1)+(t^2+1)*(2*t)*(2*t)=1) v
  have h4y : y u 8 4 = 4*v := by
    rw [show 4=2+2 by rfl, y_add, h2x, h2y]
    exact (by decide : ∀ t : ZMod 8, (2*t^2+1)*(2*t)+(2*t)*(2*t^2+1)=4*t) v
  refine ⟨?_, ?_, ?_⟩
  · rw [show 8=4+4 by rfl, x_add, h4x, h4y, hc]
    exact (by decide : ∀ t : ZMod 8, 1*1+(t^2+1)*(4*t)*(4*t)=1) v
  · rw [show 8=4+4 by rfl, y_add, h4x, h4y]
    exact (by decide : ∀ t : ZMod 8, 1*(4*t)+(4*t)*1=0) v
  · rintro ⟨k, hk⟩
    have hv : v = 2*(k : ZMod 8)+1 := by simp [v, hk]
    change y u 8 (2+1) = 5 ∧ y u 8 (4+1) = 5
    rw [y_add, y_add _ _ 4, h2x, h2y,
      h4x, h4y, h1x, h1y, hv]
    exact (by decide : ∀ t : ZMod 8,
      (2*(2*t+1)^2+1)*1+(2*(2*t+1))*(2*t+1)=5 ∧
      1*1+(4*(2*t+1))*(2*t+1)=5) k

theorem nonsquare_three_five {r : ℕ} (hu : Odd u) (hr : r%8 = 3 ∨ r%8 = 5) :
    ¬IsSquare (S u r) := by
  obtain ⟨h8x, h8y, hh⟩ := small_coefficients u
  have hper : Function.Periodic (y u 8) 8 := by
    intro k
    rw [y_add, h8y, h8x, mul_zero, zero_add, mul_one]
  have hm := hper.nsmul (r/8) (r%8)
  rw [smul_eq_mul, mul_comm (r/8), Nat.mod_add_div] at hm
  have h5 : y u 8 r = 5 := by
    rw [hm]
    rcases hr with h | h
    · rw [h, (hh hu).1]
    · rw [h, (hh hu).2]
  rintro ⟨z, he⟩
  rw [y, ← S_cast, Int.cast_natCast, he, Nat.cast_mul] at h5
  exact (by decide : ∀ t : ZMod 8, t*t ≠ 5) z h5

/-- A local certificate at an index prime. The Jacobi certificate may
use any positive denominator supported on the radicand. -/
def Local (p : ℕ) : Prop :=
  p ∣ u ^ 2 + 1 ∨ (Odd u ∧ (p%8 = 3 ∨ p%8 = 5)) ∨
    ∃ g : ℕ, 0 < g ∧ Supported u g ∧ J(p | g) = -1

theorem local_stable {p h : ℕ} (ht : Local u p) (hh : Odd h) :
    Local (tracePart u h) p := by
  rcases ht with hp | ⟨hu, hr⟩ | ⟨g, hg, hs, hj⟩
  · left
    rw [norm_odd u hh]
    exact dvd_mul_of_dvd_left hp _
  · refine Or.inr (Or.inl ⟨?_, hr⟩)
    have he : Odd (u ^ 2) := hu.pow
    have hd : 2 ∣ tracePart u h ^ 2 + 1 := by
      rw [norm_odd u hh]
      apply dvd_mul_of_dvd_left
      have := Nat.odd_iff.mp he
      omega
    apply (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [Nat.odd_iff]
    omega
  · refine Or.inr (Or.inr ⟨g, hg, ?_, hj⟩)
    intro q hq hqd
    rw [norm_odd u hh]
    exact dvd_mul_of_dvd_left (hs q hq hqd) _

theorem local_nonsquare {p : ℕ} (hp : p.Prime) (ho : Odd p) (ht : Local u p) :
    ¬IsSquare (S u p) := by
  rcases ht with hd | ⟨hu, hr⟩ | ⟨g, _, hs, hj⟩
  · exact prime_index_nonsquare u hp ho hd
  · exact nonsquare_three_five u hu hr
  · have hh := symbol_supported u hs ho
    rw [hj] at hh
    rintro ⟨z, hz⟩
    rw [hz, Nat.cast_mul, jacobiSym.mul_left] at hh
    nlinarith [sq_nonneg J(z | g)]

theorem local_product (h5 : 5 ∣ u ^ 2 + 1) {n : ℕ} (hn : Odd n)
    (ht : ∀ p : ℕ, p.Prime → p ∣ n → Local u p) :
    layerProduct n ≤ outsideProduct u n := by
  let G := fun v : ℕ => 5 ∣ v ^ 2 + 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → Local v p
  have stable : ∀ v h : ℕ, G v → Odd h → G (tracePart v h) := by
    intro v h hv hh
    exact ⟨five_stable v hv.1 hh, fun p hp hd => local_stable v (hv.2 p hp hd) hh⟩
  apply descending_blocks u n G stable _ ⟨h5, ht⟩ hn (dvd_refl _)
  intro v p a hv hp ho _ hpn hN
  exact exterior_product_power v hp ho hN
    (fun _ => local_nonsquare _ hp ho (local_stable v (hv.2 p hp hpn) ho.pow))
    (fun _ _ _ hq he => exterior_singleton v hp ho hN hv.1 hq he) a

/-- The factor indexed by d always retains every odd-valuation
prime outside its own radicand. The preceding index is arbitrary. -/
theorem outside_suffix {h d : ℕ} (hh : Odd h) (hd : Odd d) :
    outsideProduct (tracePart u h) d ∣ outsideProduct u (h*d) := by
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  rw [outsideSet, Finset.mem_filter, norm_odd u hh] at hq
  obtain ⟨hqv, hqe, hv⟩ := hq
  have hhq : ¬q ∣ S u h := fun hy =>
    hqe (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) _)
  rw [outsideSet, Finset.mem_filter, S_composition u hh,
    Nat.primeFactors_mul (S_odd u hh).pos.ne' (S_odd _ hd).pos.ne',
    Nat.factorization_mul (S_odd u hh).pos.ne' (S_odd _ hd).pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hhq, zero_add]
  exact ⟨Finset.mem_union.mpr (Or.inr hqv), fun hN => hqe (dvd_mul_of_dvd_left hN _), hv⟩

theorem outside_positive (n : ℕ) : 0 < outsideProduct u n := by
  apply Finset.prod_pos
  intro q hq
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos

theorem local_divisor_bound (h5 : 5 ∣ u ^ 2 + 1) {n d : ℕ} (hn : Odd n) (hd : d ∣ n)
    (ht : ∀ p : ℕ, p.Prime → p ∣ d → Local u p) :
    layerProduct d ≤ outsideProduct u n := by
  obtain ⟨h, rfl⟩ := hd
  rw [mul_comm d h]
  obtain ⟨od, oh⟩ := Nat.odd_mul.mp hn
  have ht' := fun p hp hpd => local_stable u (ht p hp hpd) oh
  exact (local_product _ (five_stable u h5 oh) od ht').trans
    (Nat.le_of_dvd (outside_positive u _) (outside_suffix u oh od))

/-- Twelve of the sixteen unit classes modulo 40 and the prime
5 have a certificate independent of b. Further primes dividing the
actual radicand are always allowed. -/
theorem benchmark_local (b : ℕ) {n d : ℕ} (hn : Odd n) (hd : d ∣ n)
    (ht : ∀ p : ℕ, p.Prime → p ∣ d →
      p ∣ (13 * 29 ^ b) ^ 2 + 1 ∨ p = 5 ∨ p%8 = 3 ∨ p%8 = 5 ∨ p%5 = 2 ∨ p%5 = 3) :
    layerProduct d ≤ outsideProduct (13 * 29 ^ b) n := by
  have h5 : 5 ∣ (13 * 29 ^ b) ^ 2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm b, pow_mul,
      show (29 : ZMod 5) ^ 2 = 1 by decide, one_pow, mul_one]
    decide
  have ho : Odd (13*29^b) := (by decide : Odd 13).mul (by decide : Odd 29).pow
  apply local_divisor_bound _ h5 hn hd
  intro p hp hpd
  rcases ht p hp hpd with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inl (h.symm ▸ h5)
  · exact Or.inr (Or.inl ⟨ho, Or.inl h⟩)
  · exact Or.inr (Or.inl ⟨ho, Or.inr h⟩)
  · refine Or.inr (Or.inr ⟨5, by decide, fun _ _ ht => ht.trans h5, ?_⟩)
    rcases h with h | h
    · have hm : p ≡ 2 [MOD 5] := by simpa [Nat.ModEq] using h
      rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hm)]
      norm_num
    · have hm : p ≡ 3 [MOD 5] := by simpa [Nat.ModEq] using h
      rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hm)]
      norm_num

end PellLucasSymbols

#print axioms PellLucasSymbols.nonsquare_three_five
#print axioms PellLucasSymbols.local_nonsquare
#print axioms PellLucasSymbols.local_product
#print axioms PellLucasSymbols.outside_suffix
#print axioms PellLucasSymbols.local_divisor_bound
#print axioms PellLucasSymbols.benchmark_local
