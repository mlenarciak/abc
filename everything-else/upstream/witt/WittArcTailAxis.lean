import WittArcTailDefs
import WittArcClear
import WittEndAxis

/-! # The initial coefficient on a family with separated coordinate degrees -/

noncomputable section

namespace ABCHeight.WittArc

open Polynomial WittVector

variable {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {j N : ℕ}

/-- The degree estimate for substitution in a multivariate polynomial. -/
theorem arc_subst_degree (P : MP k) (v : ℕ → Polynomial k) {b : ℕ}
    (h : ∀ i, (v i).natDegree ≤ b) :
    (MvPolynomial.eval₂Hom C v P).natDegree ≤ b * P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro e he
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le ..).trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left b (MvPolynomial.le_totalDegree he))
  rw [Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [natDegree_pow, mul_comm]
  exact Nat.mul_le_mul_right _ (h i)

/-- The universal jth coefficient of B. -/
def universalB (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (j : ℕ) : MP k :=
  (B (WittVector.mk p MvPolynomial.X : WittVector p (MP k))).coeff j

theorem universalB_eval (W : WittVector p (Polynomial k)) (j : ℕ) :
    MvPolynomial.eval₂Hom C W.coeff (universalB p k j) = (B W).coeff j := by
  rw [universalB, ← WittVector.map_coeff, B_map]
  have hw : WittVector.map (MvPolynomial.eval₂Hom C W.coeff)
      (WittVector.mk p MvPolynomial.X : WittVector p (MP k)) = W := by
    ext1 i
    exact MvPolynomial.eval₂Hom_X' C W.coeff i
  rw [hw]

def arcAxis (p : ℕ) [Fact p.Prime] [CharP k p] (N : ℕ) (z : k) :
    WittVector p (Polynomial k) :=
  WittVector.frobenius (teichmuller p (C z) * drop (endAxis p N k))

def arcPoly (p : ℕ) [Fact p.Prime] [CharP k p] (N : ℕ) (z : k) (j : ℕ) :
    Polynomial k :=
  (WittVector.frobenius (B (arcAxis p N z))).coeff j

theorem arcPoly_eval (z t : k) (j : ℕ) :
    (arcPoly p N z j).eval t =
      (WittVector.frobenius (B (WittVector.frobenius (teichmuller p z *
        WittVector.map (evalRingHom t) (drop (endAxis p N k)))))).coeff j := by
  rw [arcPoly, ← coe_evalRingHom, ← WittVector.map_coeff, F_map, B_map, arcAxis, F_map,
    map_mul, map_teichmuller, coe_evalRingHom, eval_C]

theorem arcAxis_coeff (z : k) (j : ℕ) :
    (arcAxis p N z).coeff j = (C (z^(p^j)) * X^(N^(j+1)))^p := by
  rw [arcAxis, coeff_frobenius_charP, scale_coeff, map_pow, drop_coeff]
  simp only [endAxis, WittVector.coeff_mk, tailPower, Nat.succ_ne_zero, ite_false]

theorem arcAxis_top (z : k) (j : ℕ) :
    TopAt ((arcAxis p N z).coeff j) (p * N^(j+1)) (z ^ (p^(j+1))) := by
  have ht : TopAt (C (z^(p^j)) * X^(N^(j+1))) (N^(j+1)) (z^(p^j)) := by
    refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le, ?_⟩
    rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  rw [arcAxis_coeff, Nat.mul_comm p, pow_succ p, pow_mul]
  exact ht.pow p

theorem arcAxis_lower (hN : (universalB p k (j+1)).totalDegree < N) (z : k) :
    ((B (WittVector.init j (arcAxis p N z))).coeff (j+1)).natDegree < p * N^(j+1) := by
  have hn : 0 < N := by omega
  rw [← universalB_eval, pow_succ, ← mul_assoc]
  refine lt_of_le_of_lt (arc_subst_degree _ _ (b := p * N^j) ?_)
    (Nat.mul_lt_mul_of_pos_left hN (Nat.mul_pos hp.out.pos (pow_pos hn _)))
  intro i
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split
  · next hi =>
    exact (arcAxis_top z i).1.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hn hi))
  · simp

theorem arcPoly_top (hN : (universalB p k j).totalDegree < N) (z : k) :
    TopAt (arcPoly p N z j) (p^2 * tailPower N j) (z ^ (p * tailPower p j)) := by
  cases j with
  | zero =>
    simp [arcPoly, coeff_frobenius_charP, B_zero, tailPower, TopAt]
  | succ j =>
    let W := arcAxis p N z
    let V := WittVector.init j W
    have hh := B_coeff_diff W V j (by
      intro i hi
      simp only [V, WittVector.init, WittVector.select, WittVector.coeff_mk, ite_eq_left hi])
    have hv : V.coeff j = 0 := by
      simp [V, WittVector.init, WittVector.select, WittVector.coeff_mk]
    rw [hv, sub_zero] at hh
    have hg : TopAt (W.coeff j) (p*N^(j+1)) (z ^ p^(j+1)) := arcAxis_top z j
    have hd := arcAxis_lower hN z
    have hb : TopAt ((B W).coeff (j+1)) (p*N^(j+1)) (z ^ p^(j+1)) := by
      rw [sub_eq_iff_eq_add.mp hh]
      refine ⟨natDegree_add_le_of_degree_le hg.1 hd.le, ?_⟩
      rw [coeff_add, hg.2, coeff_eq_zero_of_natDegree_lt hd, add_zero]
    rw [arcPoly, coeff_frobenius_charP]
    simp only [tailPower, Nat.succ_ne_zero, ite_false]
    convert hb.pow p using 1
    · ring
    · rw [← pow_mul, mul_comm]

end ABCHeight.WittArc
