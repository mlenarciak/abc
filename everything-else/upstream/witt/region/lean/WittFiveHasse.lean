import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Hasse derivatives of a long congruence

The operator (1+X)^j D^[j] preserves degree and the factor (1+X)^g.
A gap of length greater than the two residual degrees plus j forces
the jth binomial coefficients of the full degrees to agree in the field.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {g B j : ℕ} {P Q : Polynomial k}

lemma power_hasse_div (j : ℕ) {F R : Polynomial k} (hd : F^B ∣ R) :
    F^(B-j) ∣ hasseDeriv j R := by
  induction B generalizing j R with
  | zero => simp
  | succ B ih =>
    rw [pow_succ'] at hd
    obtain ⟨S,rfl⟩ := hd
    rw [mul_assoc,hasseDeriv_mul]
    apply Finset.dvd_sum
    intro w hw
    rw [Finset.mem_antidiagonal] at hw
    have hu := ih w.2 (dvd_mul_right (F^B) S)
    by_cases hz : w.1 = 0
    · rw [hz,hasseDeriv_zero']
      by_cases hj : j ≤ B
      · rw [show B+1-j = (B-w.2)+1 by omega,pow_succ']
        exact mul_dvd_mul (dvd_refl _) hu
      · rw [Nat.sub_eq_zero_of_le (by omega : B+1 ≤ j),pow_zero]
        exact one_dvd _
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow F (by omega : B+1-j ≤ B-w.2)).trans hu) _

def translatedHasse (j : ℕ) (P : Polynomial k) := (1+X)^j * hasseDeriv j P

lemma hasse_unit_degree (j : ℕ) : ((1+X : Polynomial k)^j).natDegree = j := by
  have hc : (1+X : Polynomial k).natDegree = 1 := by
    simpa only [C_1,add_comm] using natDegree_X_add_C (1 : k)
  rw [natDegree_pow,hc,mul_one]

lemma hasse_unit_ne (j : ℕ) : (1+X : Polynomial k)^j ≠ 0 := by
  have h : ((1+X : Polynomial k)^j).coeff 0 = 1 := by
    rw [coeff_one_add_X_pow,Nat.choose_zero_right,Nat.cast_one]
  intro hz
  rw [hz,coeff_zero] at h
  exact zero_ne_one h

lemma translatedHasse_deg (j : ℕ) (P : Polynomial k) :
    (translatedHasse j P).natDegree ≤ P.natDegree := by
  by_cases hj : j ≤ P.natDegree
  · apply natDegree_mul_le.trans
    rw [hasse_unit_degree]
    have := natDegree_hasseDeriv_le P j
    omega
  · rw [translatedHasse,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega),mul_zero,natDegree_zero]
    exact Nat.zero_le _

lemma translatedHasse_top (j : ℕ) (P : Polynomial k) :
    (translatedHasse j P).coeff P.natDegree = (P.natDegree.choose j : k) * P.coeff P.natDegree := by
  by_cases hj : j ≤ P.natDegree
  · have hc := coeff_mul_add_eq_of_natDegree_le (hasse_unit_degree (k := k) j).le
      (natDegree_hasseDeriv_le P j)
    rw [Nat.add_sub_of_le hj,coeff_one_add_X_pow,Nat.choose_self,Nat.cast_one,one_mul,
      hasseDeriv_coeff,Nat.sub_add_cancel hj] at hc
    exact hc
  · rw [translatedHasse,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega),mul_zero,coeff_zero,
      Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

lemma translatedHasse_quotient (j g : ℕ) {P : Polynomial k} (hn : P ≠ 0) :
    ∃ A : Polynomial k, translatedHasse j ((1+X)^g * P) = (1+X)^g * A ∧
      A.natDegree ≤ P.natDegree ∧
      A.coeff P.natDegree = ((g+P.natDegree).choose j : k) * P.coeff P.natDegree := by
  let R : Polynomial k := (1+X)^g
  have hr : R ≠ 0 := hasse_unit_ne _
  have hd : R ∣ translatedHasse j (R*P) := by
    exact (pow_dvd_pow _ (by omega : g ≤ j+(g-j))).trans (by
      rw [pow_add]
      exact mul_dvd_mul (dvd_refl _) (power_hasse_div j (dvd_mul_right _ _)))
  obtain ⟨A,hA⟩ := hd
  have ha : A.natDegree ≤ P.natDegree := by
    by_cases hz : A = 0
    · simp [hz]
    have ht := translatedHasse_deg j (R*P)
    rw [hA,natDegree_mul hr hz,natDegree_mul hr hn] at ht
    omega
  refine ⟨A,hA,ha,?_⟩
  have hc := translatedHasse_top j (R*P)
  rw [hA,natDegree_mul hr hn,coeff_mul_add_eq_of_natDegree_le le_rfl ha,
    coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl] at hc
  unfold R at hc
  rw [hasse_unit_degree,coeff_one_add_X_pow,Nat.choose_self,Nat.cast_one,one_mul,one_mul] at hc
  exact hc

lemma hasse_gap_counts (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hd : X^B ∣ Q-(1+X)^g*P) (hB : Q.natDegree+P.natDegree+j < B) :
    (Q.natDegree.choose j : k) = ((g+P.natDegree).choose j : k) := by
  obtain ⟨A,hA,ha,hc⟩ := translatedHasse_quotient j g hP
  let R := Q-(1+X)^g*P
  have he : translatedHasse j Q * P - Q*A = translatedHasse j R * P - R*A := by
    have hu : translatedHasse j R = translatedHasse j Q - (1+X)^g*A := by
      unfold R
      rw [← hA]
      unfold translatedHasse
      rw [map_sub,mul_sub]
    rw [hu]
    unfold R
    ring
  have ht : X^(B-j) ∣ translatedHasse j Q * P - Q*A := by
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (power_hasse_div j hd) _) _)
      (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hd) _)
  have heq : translatedHasse j Q * P = Q*A := by
    apply sub_eq_zero.mp
    by_contra hn
    have hh := natDegree_le_of_dvd ht hn
    rw [natDegree_X_pow] at hh
    have hl := hh.trans ((natDegree_sub_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add_right (translatedHasse_deg ..) _))
      (natDegree_mul_le.trans (Nat.add_le_add_left ha _))))
    omega
  have hh := congrArg (fun R : Polynomial k => R.coeff (Q.natDegree+P.natDegree)) heq
  rw [coeff_mul_add_eq_of_natDegree_le (translatedHasse_deg ..) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl ha,translatedHasse_top,hc,← mul_assoc (Q.coeff _),
    mul_comm (Q.coeff _)] at hh
  have hp : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hq : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  exact mul_right_cancel₀ hq (mul_right_cancel₀ hp hh)

end ABCHeight.WittArc
