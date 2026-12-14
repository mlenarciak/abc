import WittFlagStrip

/-!
# Rounded degree budgets in the normalized chart
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset Polynomial WittVector

variable {k : Type*} [Field k] [Infinite k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h n m r : ℕ} {Q P R : MP k} {z : Exp}

lemma round_allowance {p r i m : ℕ} (hi : i % p = 0) (hh : r+i ≤ m) :
    i ≤ p*((m-r)/p) := by
  obtain ⟨a,rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  by_cases hp : p = 0
  · simp [hp]
  apply Nat.mul_le_mul_left
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp)).mpr
  rw [mul_comm]
  omega

lemma Stripped.other (H : Stripped p r Q P)
    (hQ : ∀ e ∈ Q.support, Fits (h+1) e) (hm : Opposite p (weights p Q) (chart p h Q) m) :
    Opposite p (weights p P) (chart p h P) (p*((m-r)/p)) := by
  intro W
  let A (i : ℕ) := X^i * expand k p (shiftPolynomial W (chart p h P i))
  have hA (i : ℕ) (x : k) : (A i).eval x =
      x^i * MvPolynomial.eval (W + teichmuller p (x^p)).coeff (chart p h P i) := by
    unfold A
    rw [eval_mul,eval_pow,eval_X,expand_eq_comp_X_pow,Polynomial.eval_comp,
      eval_pow,eval_X,shiftPolynomial_eval]
  obtain ⟨U,hU,hval⟩ := hm.residue r W
  have he : U = X^r * ∑ i ∈ weights p P, A i := by
    apply Polynomial.funext
    intro x
    rw [hval,H.weights_eq,sum_image (fun _ _ _ _ he => Nat.add_left_cancel he),eval_mul,
      eval_pow,eval_X,eval_finsetSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [H.chart_eq hQ hi,hA,pow_add,mul_assoc]
  refine ⟨∑ i ∈ weights p P, A i, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hz : j%p = 0
    · have hlt : m < j+r := by
        by_contra! hle
        exact hj.not_ge (round_allowance hz (by rwa [add_comm]))
      have hh := coeff_eq_zero_of_natDegree_lt (hU.trans_lt hlt)
      rwa [he,coeff_X_pow_mul] at hh
    · rw [finsetSum_coeff]
      apply sum_eq_zero
      intro i hi
      exact shiftPolynomial_gap W _ i j (fun he' => hz (he'.symm.trans (H.mod_zero hi)))
  · intro x
    simp only [eval_finsetSum,hA]

end ABCHeight.WittArc
