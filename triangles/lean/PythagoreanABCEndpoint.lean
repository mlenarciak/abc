/-
Max Lenarciak. Part of the triangle supplement, released under Apache 2.0.
The namespace Iut.ProofWork.Pythagorean belongs to this project.
-/
import Iut.Abc.Classical
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Tactic

/-! # Failure of the linear radical bound on primitive Pythagorean triples

Choose n so that a large power of 3 divides 4^n − 1. The other leg is a
power of 2, so its size costs only one prime in the radical.
-/

namespace Iut.ProofWork.Pythagorean

open UniqueFactorizationMonoid

theorem linear_bound_fails (B : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x.Coprime y ∧ x^2+y^2=z^2 ∧
      B * radical (x*y*z) < z^2 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (6*B) (by decide : 1 < (3:ℕ))
  let q := 3^(k+1)
  let n := Nat.totient q
  let t := 4^n
  let x := t-1
  let y := 2^(n+1)
  let z := t+1
  have hn : 0 < n := Nat.totient_pos.mpr (by dsimp [q]; positivity)
  have ht : 1 < t := one_lt_pow₀ (by decide) hn.ne'
  have hx : 0 < x := by dsimp [x]; omega
  have hy : 0 < y := by dsimp [y]; positivity
  have hxt : x+1=t := by dsimp [x]; omega
  have hq : Nat.Coprime 4 q := (show Nat.Coprime 4 3 by decide).pow_right _
  have hd : q ∣ x := (Nat.modEq_iff_dvd' ht.le).mp (Nat.ModEq.pow_totient hq).symm
  obtain ⟨d, hxd⟩ := hd
  have hdpos : 0 < d := by by_contra! he; have := Nat.eq_zero_of_le_zero he; simp_all
  have he : Even t := (show Even (4:ℕ) by decide).pow_of_ne_zero hn.ne'
  have hxo : Odd x := by obtain ⟨m,hm⟩ := he; exact ⟨m-1,by omega⟩
  have hco : x.Coprime y := hxo.coprime_two_right.pow_right _
  have hy2 : y^2 = 4*t := by
    dsimp [y,t]
    rw [pow_succ 2 n,mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul,show 2^2=4 by decide]
    ring
  have heq : x^2+y^2=z^2 := by
    dsimp [z]
    rw [hy2,← hxt]
    ring
  have hprime : radical q = 3 := by
    rw [show q = 3^(k+1) by rfl, radical_pow _ (by omega)]
    exact radical_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 3))
  have hradx : radical x ≤ 3*d := by
    rw [hxd]
    exact (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd).trans
      (by rw [hprime]; exact Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.mpr hdpos.ne'))
  have hrady : radical y = 2 := by
    rw [show y = 2^(n+1) by rfl, radical_pow _ (by omega)]
    exact radical_of_prime (Nat.prime_iff.mp (by decide : Nat.Prime 2))
  have hrad : radical (x*y*z) ≤ 6*d*z := by
    have h₁ := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos (x*y)) (Nat.radical_pos z))
      (radical_mul_dvd (a := x*y) (b := z))
    have h₂ := Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos x) (Nat.radical_pos y))
      (radical_mul_dvd (a := x) (b := y))
    have hz : radical z ≤ z := Nat.radical_le_self_iff.mpr (by dsimp [z]; omega)
    calc
      _ ≤ (radical x*radical y)*radical z := h₁.trans (Nat.mul_le_mul_right _ h₂)
      _ ≤ (3*d*2)*z := Nat.mul_le_mul (Nat.mul_le_mul hradx hrady.le) hz
      _ = _ := by ring
  refine ⟨x,y,z,hx,hy,hco,heq,?_⟩
  have hq' : 6*B ≤ q := hk.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
  calc
    B*radical (x*y*z) ≤ (6*B)*d*z := (Nat.mul_le_mul_left B hrad).trans_eq (by ring)
    _ ≤ q*d*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq')
    _ = x*z := by rw [← hxd]
    _ < z*z := Nat.mul_lt_mul_of_pos_right (by dsimp [x,z]; omega) (by dsimp [z]; omega)
    _ = _ := by ring

/-- Even allowing an arbitrary real constant does not give the
right-triangle inequality at exponent one. -/
theorem no_linear_constant :
    ¬ ∃ C : ℝ, ∀ x y z : ℕ, 0 < x → 0 < y → x.Coprime y → x^2+y^2=z^2 →
      (z:ℝ)^2 ≤ C * ((radical (x*y*z) : ℕ) : ℝ) := by
  rintro ⟨C,hC⟩
  obtain ⟨x,y,z,hx,hy,hco,hpy,hbig⟩ := linear_bound_fails ⌈C⌉₊
  have hz := hC x y z hx hy hco hpy
  have hb : (z:ℝ)^2 ≤ (⌈C⌉₊:ℝ) * ((radical (x*y*z) : ℕ) : ℝ) :=
    hz.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  exact (not_lt_of_ge hb) (by exact_mod_cast hbig)

#print axioms linear_bound_fails
#print axioms no_linear_constant

end Iut.ProofWork.Pythagorean
