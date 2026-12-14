import WittFaceCut
import Mathlib.Algebra.Polynomial.Derivative

/-!
# An exact differential identity from a gap on a face

A sufficiently long lacuna forces the logarithmic derivatives of the
two short polynomials to agree in the function field. Their difference
at infinity therefore determines the displacement modulo p.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {g B a l D p : ℕ} {P Q : Polynomial k}

def translatedEuler (P : Polynomial k) := (1+X)*derivative P

lemma translatedEuler_deg (P : Polynomial k) : (translatedEuler P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|n) hn
  · omega
  rw [translatedEuler,add_mul,one_mul,coeff_add,coeff_X_mul,coeff_derivative,
    coeff_derivative,coeff_eq_zero_of_natDegree_lt hn,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+1+1),zero_mul,zero_mul,zero_add]

lemma translatedEuler_top (P : Polynomial k) :
    (translatedEuler P).coeff P.natDegree = P.coeff P.natDegree * (P.natDegree : k) := by
  rw [translatedEuler,add_mul,one_mul,coeff_add,coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),zero_mul,zero_add]
  cases P.natDegree with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero,mul_zero]
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

lemma translatedEuler_pow (P : Polynomial k) (g : ℕ) :
    translatedEuler ((1+X)^g*P) = (1+X)^g * (translatedEuler P + C (g:k) * P) := by
  cases g with
  | zero => simp
  | succ g =>
    rw [translatedEuler,translatedEuler,derivative_mul,derivative_pow_succ,
      derivative_add,derivative_one,derivative_X,zero_add,pow_succ,Nat.cast_succ]
    ring

lemma translatedEuler_gap
    (hd : X^B ∣ Q-(1+X)^g*P) (hB : Q.natDegree+P.natDegree+1 < B) :
    translatedEuler Q*P = Q*(translatedEuler P + C (g:k)*P) := by
  let R := Q-(1+X)^g*P
  let A := translatedEuler P + C (g:k)*P
  have ha : A.natDegree ≤ P.natDegree :=
    natDegree_add_le_of_degree_le (translatedEuler_deg _) (natDegree_C_mul_le ..)
  have he : translatedEuler Q * P - Q*A = translatedEuler R * P - R*A := by
    have hu : translatedEuler R = translatedEuler Q - (1+X)^g*A := by
      unfold R A
      rw [← translatedEuler_pow]
      unfold translatedEuler
      rw [map_sub,mul_sub]
    rw [hu]
    unfold R
    ring
  have ht : X^(B-1) ∣ translatedEuler Q * P - Q*A := by
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_sub_one_dvd_derivative_of_pow_dvd hd) _) _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hd) _)
  apply sub_eq_zero.mp
  by_contra hn
  have hh := natDegree_le_of_dvd ht hn
  rw [natDegree_X_pow] at hh
  have hl := hh.trans ((natDegree_sub_le ..).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add_right (translatedEuler_deg _) _))
    (natDegree_mul_le.trans (Nat.add_le_add_left ha _))))
  omega

lemma translatedEuler_counts (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hd : X^B ∣ Q-(1+X)^g*P) (hB : Q.natDegree+P.natDegree+1 < B) :
    (Q.natDegree : k) = (P.natDegree : k) + (g:k) := by
  have ha : (translatedEuler P + C (g:k)*P).natDegree ≤ P.natDegree :=
    natDegree_add_le_of_degree_le (translatedEuler_deg _) (natDegree_C_mul_le ..)
  have he := congrArg (fun R : Polynomial k => R.coeff (Q.natDegree+P.natDegree))
    (translatedEuler_gap hd hB)
  rw [coeff_mul_add_eq_of_natDegree_le (translatedEuler_deg _) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl ha,translatedEuler_top,coeff_add,
    translatedEuler_top,coeff_C_mul] at he
  have hp : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hq : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  rw [mul_assoc] at he
  have hu := mul_left_cancel₀ hq he
  rw [mul_comm (P.coeff _),← add_mul] at hu
  exact mul_right_cancel₀ hp hu

lemma derivative_residue [Fact p.Prime] [CharP k p]
    (hQ : Q.natDegree ≤ D) (hn : Q ≠ 0) (hP : P.natDegree ≤ l)
    (hB : D+l+1 < B) (hd : X^B ∣ Q-(1+X)^(a-l)*P) :
    a % p ≤ l+D := by
  have hp := (Fact.out : p.Prime).pos
  have hP' : P ≠ 0 := by
    intro he
    rw [he,mul_zero,sub_zero] at hd
    have := natDegree_le_of_dvd hd hn
    rw [natDegree_X_pow] at this
    omega
  have hc := translatedEuler_counts hP' hn hd (by omega)
  by_contra! hlt
  have hu := Nat.mod_lt a hp
  have hx : (a-l)%p = a%p-l := by
    have hh := Nat.mod_add_div a p
    have hv : a-l = a%p-l+p*(a/p) := by omega
    rw [hv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  let v := P.natDegree+(a%p-l)
  have he : (Q.natDegree : k) = (v : k) := by
    unfold v
    rw [Nat.cast_add,← hx,← CharP.cast_eq_mod, hc]
  have hq : Q.natDegree < v := by unfold v; omega
  have hz : ((v-Q.natDegree : ℕ) : k) = 0 := by
    rw [Nat.cast_sub hq.le,he,sub_self]
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) ((CharP.cast_eq_zero_iff k p _).mp hz)
  unfold v at *
  omega

end ABCHeight.WittArc
