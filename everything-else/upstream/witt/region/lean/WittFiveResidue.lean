import WittFiveHasse
import Mathlib.Data.Nat.Choose.Lucas

/-! # Congruent degrees at each scale allowed by the gap -/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {p a b e : ℕ} [Fact p.Prime]

lemma binomial_digit_congr (a j : ℕ) :
    a.choose (p*j) ≡ (a/p).choose j [MOD p] := by
  have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := p*j)
  rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,
    Nat.choose_zero_right,one_mul] at H
  exact H

lemma binomial_mod_eq (h : ∀ j ≤ p^e, a.choose j ≡ b.choose j [MOD p]) :
    a%p^(e+1) = b%p^(e+1) := by
  have hh := h 1 (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
  rw [Nat.choose_one_right,Nat.choose_one_right] at hh
  induction e generalizing a b with
  | zero =>
    rw [zero_add,pow_one]
    exact hh
  | succ e ih =>
    have hv : ∀ j ≤ p^e, (a/p).choose j ≡ (b/p).choose j [MOD p] := by
      intro j hj
      refine (binomial_digit_congr a j).symm.trans ((h (p*j) ?_).trans (binomial_digit_congr b j))
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hj
    have hu := hv 1 (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    rw [Nat.choose_one_right,Nat.choose_one_right] at hu
    have ht (x : ℕ) : x%p^(e+1+1) = x%p + p*(x/p%p^(e+1)) := by
      rw [← Nat.mod_add_div (x%p^(e+1+1)) p,pow_succ',Nat.mod_mul_right_div_self,
        Nat.mod_mul_right_mod]
    rw [ht,ht,ih hv hu,show a%p=b%p from hh]

variable {k : Type*} [Field k] [CharP k p] {B l D : ℕ} {P Q : Polynomial k}

lemma hasse_residue (hQ : Q.natDegree ≤ D) (hn : Q ≠ 0) (hP : P.natDegree ≤ l)
    (hB : D+l+p^e < B) (hd : X^B ∣ Q-(1+X)^(a-l)*P) :
    a % p^(e+1) ≤ l+D := by
  have hP' : P ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_zero] at hd
    have := natDegree_le_of_dvd hd hn
    rw [natDegree_X_pow] at this
    omega
  have h : Q.natDegree%p^(e+1) = (a-l+P.natDegree)%p^(e+1) := by
    apply binomial_mod_eq
    intro j hj
    exact (CharP.cast_eq_iff_mod_eq k p).mp (hasse_gap_counts hP' hn hd (by omega))
  by_cases ha : l ≤ a
  · have hh : a = (a-l+P.natDegree)+(l-P.natDegree) := by omega
    conv_lhs => rw [hh,Nat.add_mod,← h,← Nat.add_mod]
    exact (Nat.mod_le ..).trans (by omega)
  · exact (Nat.mod_le ..).trans (by omega)

end ABCHeight.WittArc
