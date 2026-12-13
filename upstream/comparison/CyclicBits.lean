import CyclicRank
import Mathlib.Tactic.Ring

/-!
Binary polynomial divisors of X^(2^e) - 1 of every degree less than
2^e. Their cyclic multiplication operators give every positive rank.
-/

namespace ABCHeight.Cyclic

open Module Polynomial

theorem divisor_exists (e d : ℕ) (hd : d < 2 ^ e) :
    ∃ p : ℚ[X], p.Monic ∧ p.natDegree = d ∧ p.coeff 0 = 1 ∧
      (∀ i, p.coeff i = 0 ∨ p.coeff i = 1) ∧ p ∣ X^(2^e) - 1 := by
  induction e generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    refine ⟨1, monic_one, by simp [this], by simp, ?_, one_dvd _⟩
    intro i
    rw [coeff_one]
    split <;> simp
  | succ e ih =>
    let m := 2 ^ e
    have hm : 0 < m := Nat.two_pow_pos _
    have size : 2^(e+1) = m + m := by rw [pow_succ]; exact Nat.mul_two _
    have hsplit : (X:ℚ[X])^(2^(e+1)) - 1 =
        (X^m - 1)*(X^m + 1) := by
      rw [size, pow_add]
      ring
    rw [size] at hd
    rw [hsplit]
    by_cases small : d < m
    · obtain ⟨p,hp,hdeg,h0,hcoeff,hdiv⟩ := ih d small
      exact ⟨p,hp,hdeg,h0,hcoeff,dvd_mul_of_dvd_left hdiv _⟩
    have hq : (X^m + 1 : ℚ[X]).Monic := by
      simpa using monic_X_pow_add_C (1:ℚ) hm.ne'
    have dq : (X^m + 1 : ℚ[X]).natDegree = m := by
      simp
    obtain ⟨p,hp,hdeg,h0,hcoeff,hdiv⟩ := ih (d-m) (by change d-m < m; omega)
    refine ⟨p*(X^m+1), hp.mul hq, ?_, ?_, ?_, mul_dvd_mul hdiv (dvd_refl _)⟩
    · rw [natDegree_mul hp.ne_zero hq.ne_zero,hdeg,dq]
      omega
    · rw [mul_add,mul_one,coeff_add,coeff_mul_X_pow',ite_eq_right (by omega : ¬m ≤ 0),zero_add,h0]
    intro i
    rw [mul_add,mul_one,coeff_add,coeff_mul_X_pow']
    split
    · rw [coeff_eq_zero_of_natDegree_lt (p:=p) (by omega : p.natDegree < i),add_zero]
      exact hcoeff _
    · rw [zero_add]
      exact hcoeff _

theorem all_ranks (e a : ℕ) (ha : 0 < a) (hle : a ≤ 2^e) :
    ∃ p : ℚ[X], p.natDegree = 2^e - a ∧ p.coeff 0 = 1 ∧ p.coeff (2^e - a) = 1 ∧
      (∀ i, p.coeff i = 0 ∨ p.coeff i = 1) ∧
      finrank ℚ (cyclicMul (X^(2^e) - 1) p).range = a := by
  obtain ⟨p,hp,hd,h0,hb,r,hr⟩ := divisor_exists e (2^e-a) (by omega)
  refine ⟨p,hd,h0,by rw [← hd]; exact hp.coeff_natDegree,hb,?_⟩
  have de : ((X:ℚ[X])^(2^e) - 1).natDegree = 2^e := by
    simpa using (natDegree_X_pow_sub_C (r:=(1:ℚ)) (n:=2^e))
  have ne : r ≠ 0 := by
    intro hr0
    rw [hr,hr0,mul_zero,natDegree_zero] at de
    omega
  rw [hr, natDegree_mul hp.ne_zero ne] at de
  rw [factor_rank hr.symm hp.ne_zero]
  omega

#print axioms all_ranks

end ABCHeight.Cyclic
