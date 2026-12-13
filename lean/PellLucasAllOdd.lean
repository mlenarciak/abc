import PellLucasLayer
import ProjectiveTwoBlock

/-!
The product bound at every odd index whenever 5 divides the
radicand, in particular on the benchmark progression. The argument
is conditional in Lean only on the indicated quartic uniqueness
theorem. The written proof in Note 85 cites the external result.
-/

namespace PellLucasSymbols

open Torus ProjectiveCharacter
variable (u : ℕ) {p q a z : ℕ}

private theorem side_mod {P : ℕ} (hP : 1 < P) (hq : q.Prime)
    (hs : P ∣ q-1 ∨ P ∣ q+1) : q % P = 1 ∨ q % P = P-1 := by
  rcases hs with h | h
  · have hm := (Nat.modEq_iff_dvd' hq.one_lt.le).mpr h
    exact Or.inl (Eq.trans (show q % P = 1 % P from hm.symm) (Nat.mod_eq_of_lt hP))
  · have he := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, Nat.mod_eq_of_lt hP] at he
    have := Nat.mod_lt q (by omega : 0 < P)
    by_cases hlt : q%P + 1 < P
    · rw [Nat.mod_eq_of_lt hlt] at he
      omega
    · omega

/-- At every singleton layer outside the initial radicand with
5 dividing that radicand, even the nonsplit case costs P². -/
theorem exterior_singleton (hp : p.Prime) (ho : Odd p) (hN : ¬p ∣ u ^ 2 + 1)
    (h5 : 5 ∣ u ^ 2 + 1) (hq : q.Prime)
    (he : S (tracePart u (p ^ a)) p = q * z ^ 2) :
    (p^(a+1)) ^ 2 ≤ q := by
  letI : Fact q.Prime := ⟨hq⟩
  let P := p ^ (a+1)
  have hP : 1 < P := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero a)
  letI : NeZero P := ⟨by omega⟩
  have hqd : q ∣ S (tracePart u (p ^ a)) p := he.symm ▸ dvd_mul_right _ _
  obtain ⟨hqe, h4, _, hside, hr⟩ := exterior_rank u hp ho hN hq hqd
  have hqN : ¬q ∣ u ^ 2 + 1 := fun h => hqe (dvd_mul_of_dvd_left h _)
  have hneq5 : q ≠ 5 := fun h => hqN (h.symm ▸ h5)
  have hq9 : 9 ≤ q := by have := hq.two_le; omega
  have h2 : (2 : ZMod q) ≠ 0 := by
    have hnd : ¬q ∣ 2 := fun h => by have := Nat.le_of_dvd (show 0 < 2 by decide) h; omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp hnd
  have hF : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hp3 : p = 3 ∨ 5 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  have hd : q ∣ S u P := at_power u ho he
  have hx0 : x u q P ≠ 0 := by
    intro hz
    have hx := (at_rank u (show Odd P from ho.pow) hd).2
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  have hc := c_ne u hqN
  have hs := quadraticChar_dichotomy (mul_ne_zero (mul_ne_zero h2 hc) hx0)
  rw [← ZMod.card q]
  apply two_block_power (v := columns u q) (w := twists u q) hc h2 hF hp3
    (show P = p^(a+1) by rfl) (separate u ho.pow hqN hr) (quadraticChar_dichotomy h2) hs
  · intro i
    rw [entry_column u ho.pow hd, sub_self]
    simp
  · intro i j hij
    rw [entry_column u ho.pow hd]
    apply trace_all u hp ho a he
    intro h
    exact hij (sub_eq_zero.mp (Fin.val_eq_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt h (i-j).isLt)))
  · intro i
    rw [entry_twist u ho.pow hd, sub_self]
    simp
  · intro i j h
    rw [entry_twist u ho.pow hd]
    exact twist_unit u hp ho he h
  · intro _
    rw [ZMod.card]
    by_cases h : q % 8 = 1
    · exact Or.inl ((quadraticChar_one_iff_isSquare h2).mpr
        ((ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (Or.inl h)))
    · exact Or.inr ⟨by omega, side_mod hP hq hside, fun _ => hq9⟩

/-- Conditional only on the stated special case of the quartic equation
theorem. The 5-divisibility excludes both small-index exceptions. -/
theorem all_odd_exterior (hD : QuarticUniqueness) (h5 : 5 ∣ u ^ 2 + 1)
    {n : ℕ} (hn : Odd n) :
    n ^ 2 ≤ layerProduct n ∧ layerProduct n ≤ outsideProduct u n := by
  refine ⟨layerProduct_ge_sq hn.pos.ne', ?_⟩
  apply descending_blocks u n (fun v => 5 ∣ v ^ 2 + 1)
    (fun v _ hv hh => five_stable v hv hh) _ h5 hn (dvd_refl n)
  intro v p a hv hp ho _ _ hN
  refine exterior_product_power v hp ho hN ?_
    (fun _ _ _ hq he => exterior_singleton v hp ho hN hv hq he) a
  intro i
  have hd := five_stable v hv (show Odd (p ^ i) from ho.pow)
  apply nonsquare_from_quartic _ hD _ hp ho
  have := Nat.le_of_dvd (by positivity) hd
  by_contra! h
  have hsq := Nat.pow_le_pow_left h 2
  omega

theorem benchmark_all_odd (hD : QuarticUniqueness) (b : ℕ) {n : ℕ} (hn : Odd n) :
    n ^ 2 ≤ layerProduct n ∧ layerProduct n ≤ outsideProduct (13 * 29 ^ b) n := by
  apply all_odd_exterior _ hD _ hn
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm b, pow_mul,
    show (29 : ZMod 5) ^ 2 = 1 by decide, one_pow, mul_one]
  decide

end PellLucasSymbols

#print axioms PellLucasSymbols.exterior_singleton
#print axioms PellLucasSymbols.all_odd_exterior
#print axioms PellLucasSymbols.benchmark_all_odd
