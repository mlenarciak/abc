import WeightedOctic

namespace NewtonOctic
open WeightedOctic

theorem residue {p u v : ℕ} [Fact p.Prime] (h : p ∣ u^8+7*v^8) :
    (Q ((v:ℤ)^8) ((u:ℤ)^8) : ZMod p) = 2^20*7^6*(v:ZMod p)^48 := by
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hh
  have he : (u:ZMod p)^8 = -7*(v:ZMod p)^8 := by linear_combination hh
  unfold Q
  push_cast
  rw [he]
  ring

theorem not_dvd_cofactor {p u v : ℕ} [hp : Fact p.Prime] (hc : u.Coprime v)
    (h14 : ¬p ∣ 14) (hw : p ∣ u^8+7*v^8) :
    ¬(p:ℤ) ∣ Q ((v:ℤ)^8) ((u:ℤ)^8) := by
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun h => h14 (((ZMod.natCast_eq_zero_iff ..).mp h).trans (by decide : 2 ∣ 14))
  have h7 : (7:ZMod p) ≠ 0 := by
    change ((7:ℕ):ZMod p) ≠ 0
    exact fun h => h14 (((ZMod.natCast_eq_zero_iff ..).mp h).trans (by decide : 7 ∣ 14))
  have hv : (v:ZMod p) ≠ 0 := by
    intro hz
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hw
    push_cast at hh
    simp [hz] at hh
    have hd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp hh) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    rw [hc.gcd_eq_one, Nat.dvd_one] at hd
    exact hp.out.ne_one hd
  intro hd
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd
  rw [residue hw] at he
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7)) (pow_ne_zero _ hv)) he

/-- The normalized pair is specified by its exact scaling equations. -/
theorem valuation {p u v g a b : ℕ} [hp : Fact p.Prime] (hv : 0 < v) (hu : v < u)
    (hc : u.Coprime v) (h14 : ¬p ∣ 14) (hw : p ∣ u^8+7*v^8)
    (hg : g ∣ 56) (ha : g*a = 7*(u^8-v^8)) (hb : g*b = 8*(v*u^7)) :
    padicValNat p (a^8+7*b^8) = 2*padicValNat p (u^8+7*v^8) := by
  let q := Q ((v:ℤ)^8) ((u:ℤ)^8)
  have hq : 0 < q := quotient_pos (by exact_mod_cast hv) (by exact_mod_cast hu)
  have heq : g^8*(a^8+7*b^8) = 7*(u^8+7*v^8)^2*q.toNat := by
    have hle : v^8 ≤ u^8 := Nat.pow_le_pow_left hu.le _
    have ha' : (g:ℤ)*a = 7*((u:ℤ)^8-v^8) := by exact_mod_cast ha
    have hb' : (g:ℤ)*b = 8*((v:ℤ)*u^7) := by exact_mod_cast hb
    have hid := weighted_identity (v:ℤ) (u:ℤ)
    rw [← ha', show (8:ℤ)*v*u^7 = 8*(v*u^7) by ring, ← hb'] at hid
    zify
    rw [Int.toNat_of_nonneg hq.le]
    dsimp [q]
    linear_combination hid
  have hnq : ¬p ∣ q.toNat := by
    intro h
    apply not_dvd_cofactor hc h14 hw
    change (p:ℤ) ∣ q
    rw [← Int.toNat_of_nonneg hq.le]
    exact_mod_cast h
  have hng : ¬p ∣ g := by
    intro h
    have h56 := h.trans hg
    have ht : p ∣ 2*2*14 := by simpa using h56
    rcases hp.out.dvd_mul.mp ht with h4 | h14'
    · rcases hp.out.dvd_mul.mp h4 with h2 | h2 <;> exact h14 (h2.trans (by decide : 2 ∣ 14))
    · exact h14 h14'
  have hg0 : g ≠ 0 := by intro h; simp [h] at hng
  have hq0 : q.toNat ≠ 0 := by omega
  have hw0 : u^8+7*v^8 ≠ 0 := by positivity
  have hout : a^8+7*b^8 ≠ 0 := by intro h; simp [h, hq0] at heq; omega
  have h7 : ¬p ∣ 7 := fun h => h14 (h.trans (by decide : 7 ∣ 14))
  have eq := congrArg (padicValNat p) heq
  rw [padicValNat.mul (pow_ne_zero _ hg0) hout, padicValNat.pow,
    padicValNat.mul (mul_ne_zero (by decide) (pow_ne_zero _ hw0)) hq0,
    padicValNat.mul (by decide) (pow_ne_zero _ hw0), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd hnq, padicValNat.eq_zero_of_not_dvd h7,
    padicValNat.eq_zero_of_not_dvd hng] at eq
  omega

end NewtonOctic

#print axioms NewtonOctic.residue
#print axioms NewtonOctic.not_dvd_cofactor
#print axioms NewtonOctic.valuation
