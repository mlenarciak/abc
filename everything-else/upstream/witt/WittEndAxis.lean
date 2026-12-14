import WittEndProduct
import WittArcDiff
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.FinCases

/-!
# Leading coefficients along a fast-growing Witt-coordinate substitution
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial WittVector Filter

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] {N j : ℕ}

/-- An integer polynomial of total degree D evaluated at polynomials of
degree at most B has degree at most BD. -/
theorem end_subst_degree {σ : Type*} (P : MvPolynomial σ ℤ)
    (u : σ → Polynomial k) {B : ℕ} (h : ∀ i, (u i).natDegree ≤ B) :
    (MvPolynomial.aeval u P).natDegree ≤ B * P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro e he
  refine natDegree_mul_le.trans ?_
  have hC : (algebraMap ℤ (Polynomial k) (P.coeff e)).natDegree = 0 := by
    rw [show algebraMap ℤ (Polynomial k) = Int.castRingHom _ from RingHom.ext_int ..]
    exact natDegree_intCast _
  rw [hC,zero_add]
  refine (natDegree_prod_le ..).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left B (MvPolynomial.le_totalDegree he))
  rw [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [natDegree_pow,mul_comm]
  exact Nat.mul_le_mul_right _ (h i)

def tailPower (N j : ℕ) : ℕ := if j = 0 then 0 else N^j

def endAxis (p N : ℕ) (k : Type*) [Field k] : WittVector p (Polynomial k) :=
  WittVector.mk p fun j => X^(tailPower N j)

def endShift (p : ℕ) [Fact p.Prime] (N : ℕ) (x : k) (j : ℕ) : Polynomial k :=
  (endAxis p N k + teichmuller p (C (x^p))).coeff j

def endLead (p : ℕ) (x : k) (j : ℕ) : k := if j = 0 then 1+x^p else 1

theorem endShift_eval (x t : k) (j : ℕ) :
    (endShift p N x j).eval t =
      (WittVector.map (evalRingHom t) (endAxis p N k) + teichmuller p (x^p)).coeff j := by
  have hh := WittVector.map_coeff (evalRingHom t)
    (endAxis p N k + teichmuller p (C (x^p))) j
  rw [map_add,map_teichmuller,coe_evalRingHom,eval_C] at hh
  exact hh.symm

omit [Fact p.Prime] in
theorem end_init_bound (hN : 0 < N) (j i : ℕ) :
    ((WittVector.init (j+1) (endAxis p N k)).coeff i).natDegree ≤ N^j := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk, endAxis]
  split
  · next hi =>
    rw [natDegree_X_pow, tailPower]
    split
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_right hN (Nat.le_of_lt_succ hi)
  · simp

theorem end_lower_degree (hN : (wittAdd p (j+1)).totalDegree < N) (x : k) :
    ((WittVector.init (j+1) (endAxis p N k) + teichmuller p (C (x^p))).coeff
      (j+1)).natDegree < N^(j+1) := by
  have hn : 0 < N := by omega
  rw [WittVector.add_coeff, peval, pow_succ]
  refine lt_of_le_of_lt (end_subst_degree _ _ (B := N^j) ?_)
    (Nat.mul_lt_mul_of_pos_left hN (pow_pos hn _))
  rintro ⟨b,i⟩
  fin_cases b
  · exact end_init_bound hn j i
  · change ((teichmuller p (C (x^p))).coeff i).natDegree ≤ _
    cases i with
    | zero => rw [teichmuller_coeff_zero, natDegree_C]; exact Nat.zero_le _
    | succ i =>
      rw [teichmuller_coeff_pos _ _ _ (Nat.succ_pos _)]
      simp

theorem endShift_top (hN : (wittAdd p j).totalDegree < N) (x : k) :
    TopAt (endShift p N x j) (tailPower N j) (endLead p x j) := by
  cases j with
  | zero =>
    rw [endShift,WittVector.add_coeff_zero,teichmuller_coeff_zero]
    simp only [endAxis,WittVector.coeff_mk,tailPower,endLead,ite_true,pow_zero]
    rw [← C_1,← C_add]
    exact TopAt.const _
  | succ j =>
    let W := endAxis p N k
    let V := WittVector.init (j+1) W
    let Y := teichmuller p (C (x^p))
    have hh := add_coeff_diff W V Y (j+1) (by
      intro i hi
      simp only [V,WittVector.init,WittVector.select,WittVector.coeff_mk,ite_eq_left hi])
    have hv : V.coeff (j+1) = 0 := by
      simp [V,WittVector.init,WittVector.select,WittVector.coeff_mk]
    have hw : W.coeff (j+1) = X^(N^(j+1)) := by simp [W,endAxis,tailPower]
    rw [hv,sub_zero,hw] at hh
    have hu := sub_eq_iff_eq_add.mp hh
    have hd : ((V+Y).coeff (j+1)).natDegree < N^(j+1) := end_lower_degree hN x
    change TopAt ((W+Y).coeff (j+1)) _ _
    rw [hu]
    simp only [tailPower,endLead,Nat.succ_ne_zero,ite_false]
    constructor
    · exact natDegree_add_le_of_degree_le (natDegree_X_pow _).le hd.le
    · rw [coeff_add,coeff_eq_zero_of_natDegree_lt hd,coeff_X_pow]
      simp

end ABCHeight.WittArc
