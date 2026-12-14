import WittFiveHasse
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# An exact lacuna inequality from a reversed Hasse derivative

A short congruence modulo X^(j+1) suffices as soon as the jth binomial
coefficient is nonzero. Reflect at degree a and take the Hasse derivative
of order a-j. The two sides give independent factors at 0 and -1.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {j a l D p : ℕ} {P Q : Polynomial k}

lemma reflect_unit_power (n : ℕ) :
    reflect n ((1+X : Polynomial k)^n) = (1+X)^n := by
  ext i
  rw [coeff_reflect,coeff_one_add_X_pow,coeff_one_add_X_pow]
  by_cases hi : i ≤ n
  · rw [revAt_le hi,Nat.choose_symm hi]
  · rw [revAt_eq_self_of_lt (by omega)]

lemma reflect_truncate (hj : j ≤ a) (hd : X^(j+1) ∣ Q-P)
    (hP : P.natDegree ≤ a) (hQ : Q.natDegree ≤ a) :
    hasseDeriv (a-j) (reflect a Q) = hasseDeriv (a-j) (reflect a P) := by
  ext i
  rw [hasseDeriv_coeff,hasseDeriv_coeff,coeff_reflect,coeff_reflect]
  by_cases hi : i+(a-j) ≤ a
  · have hh := X_pow_dvd_iff.mp hd (a-(i+(a-j))) (by omega)
    rw [coeff_sub,sub_eq_zero] at hh
    rw [revAt_le hi,hh]
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega :
      Q.natDegree < i+(a-j)), coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i+(a-j))]

lemma lucas_reversed_gap [CharP k p] (hQ : Q.natDegree ≤ D) (hn : Q.coeff 0 ≠ 0)
    (hP : P.natDegree ≤ l) (hd : X^(j+1) ∣ Q-(1+X)^(a-l)*P)
    (hj : ¬ p ∣ a.choose j) : j ≤ l+D := by
  have hja : j ≤ a := by
    by_contra! h
    exact hj (by rw [Nat.choose_eq_zero_of_lt h]; exact dvd_zero _)
  by_contra! hbad
  let R := hasseDeriv (a-j) (reflect a Q)
  have hnR : R ≠ 0 := by
    have hc : R.coeff j ≠ 0 := by
      unfold R
      rw [hasseDeriv_coeff,Nat.add_sub_of_le hja,Nat.choose_symm hja,coeff_reflect,
        revAt_le le_rfl,Nat.sub_self]
      exact mul_ne_zero (mt (CharP.cast_eq_zero_iff k p _).mp hj) hn
    intro hz
    exact hc (by rw [hz,coeff_zero])
  have hs : R.natDegree ≤ j := by
    apply (natDegree_hasseDeriv_le ..).trans
    have h := natDegree_reflect_le (N := a) (p := Q)
    omega
  have hx : X^(j-D) ∣ R := by
    rw [show j-D = (a-D)-(a-j) by omega]
    apply power_hasse_div
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_reflect,revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hm : (1+X)^(j-l) ∣ R := by
    have hc : (((1+X)^(a-l))*P).natDegree ≤ a := by
      apply natDegree_mul_le.trans
      rw [hasse_unit_degree]
      omega
    have hr := reflect_truncate hja hd hc (by omega)
    have ht := reflect_mul _ _ (hasse_unit_degree (k := k) (a-l)).le hP
    rw [Nat.sub_add_cancel (by omega : l ≤ a),reflect_unit_power] at ht
    unfold R
    rw [hr,ht,show j-l = (a-l)-(a-j) by omega]
    exact power_hasse_div _ (dvd_mul_right _ _)
  have hcop : IsCoprime (X : Polynomial k) (1+X) := ⟨-1,1,by ring⟩
  have he := natDegree_le_of_dvd (hcop.pow.mul_dvd hx hm) hnR
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (hasse_unit_ne _),natDegree_X_pow,
    hasse_unit_degree] at he
  omega

end ABCHeight.WittArc
