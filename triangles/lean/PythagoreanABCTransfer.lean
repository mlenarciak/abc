/-
Max Lenarciak. Part of the triangle supplement, released under Apache 2.0.
The namespace Iut.ProofWork.Pythagorean belongs to this project.
-/
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic

/-! Transfer an arbitrary coprime sum to a primitive Pythagorean triple,
with explicit control of the radical and the size of the hypotenuse. -/

namespace Iut.ProofWork.Pythagorean

open UniqueFactorizationMonoid

private theorem orderedTransfer (u v c : ℕ) (hu : 0 < u) (hv : 0 < v)
    (huv : u.Coprime v) (hs : u + v = c) (hodd : v % 2 = 1) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x^2 + y^2 = z^2 ∧
      c^4 ≤ z^2 ∧ radical (x*y*z) ≤ 8 * radical (u*v*c) * c^3 := by
  let x := v * (c + u)
  let y := 2 * c * u
  let z := c^2 + u^2
  have hc : 0 < c := by omega
  have huc : u ≤ c := by omega
  have hcu : c.Coprime u := hs ▸ Nat.coprime_self_add_left.mpr huv.symm
  have hx : (x : ℤ) = (c : ℤ)^2 - (u : ℤ)^2 := by
    dsimp [x]
    rw [← hs]
    push_cast
    ring
  have hy : (y : ℤ) = 2 * (c : ℤ) * (u : ℤ) := by simp [y]
  have hz : (z : ℤ) = (c : ℤ)^2 + (u : ℤ)^2 := by simp [z]
  have hpar : ((c : ℤ) % 2 = 0 ∧ (u : ℤ) % 2 = 1) ∨
      ((c : ℤ) % 2 = 1 ∧ (u : ℤ) % 2 = 0) := by omega
  have hp := (@PythagoreanTriple.coprime_classification (x : ℤ) (y : ℤ) (z : ℤ)).2
    ⟨(c : ℤ), (u : ℤ), Or.inl ⟨hx, hy⟩, Or.inl hz, hcu, hpar⟩
  have heq : x^2 + y^2 = z^2 := by
    simp only [pow_two]
    exact_mod_cast hp.1.eq
  refine ⟨x, y, z, by dsimp [x]; positivity, by dsimp [y]; positivity, hp.2, heq, ?_, ?_⟩
  · calc c^4 = (c^2)^2 := by ring
         _ ≤ z^2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) 2
  · let extra := 2 * (c + u) * z
    have hsplit : x*y*z = (u*v*c)*extra := by dsimp [x,y,extra]; ring
    have hzle : z ≤ 2*c^2 := by
      dsimp [z]
      have h := Nat.pow_le_pow_left huc 2
      omega
    have hextra : extra ≤ 8*c^3 := calc
      extra ≤ 2 * (2*c) * (2*c^2) := by
        dsimp [extra]
        gcongr
        omega
      _ = _ := by ring
    have hpos : 0 < extra := by dsimp [extra,z]; positivity
    rw [hsplit]
    calc
      radical ((u*v*c)*extra) ≤ radical (u*v*c) * radical extra :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd
      _ ≤ radical (u*v*c) * (8*c^3) :=
        Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr hpos.ne').trans hextra)
      _ = _ := by ring

theorem transfer (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hs : a+b=c) :
    ∃ x y z : ℕ, 0<x ∧ 0<y ∧ x.Coprime y ∧ x^2+y^2=z^2 ∧ c^4 ≤ z^2 ∧
      radical (x*y*z) ≤ 8 * radical (a*b*c) * c^3 := by
  by_cases h : b % 2 = 1
  · exact orderedTransfer a b c ha hb hab hs h
  · have hoa : a % 2 = 1 := by
      by_contra h'
      have hd := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
      rw [hab.gcd_eq_one] at hd
      omega
    simpa only [Nat.mul_comm b a] using orderedTransfer b a c hb ha hab.symm
      ((Nat.add_comm b a).trans hs) hoa

#print axioms transfer

end Iut.ProofWork.Pythagorean
