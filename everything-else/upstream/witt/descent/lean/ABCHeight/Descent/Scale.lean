import ABCHeight.Descent.Amplitude

/-!
# Exact coefficientwise scaling and second-order differences
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {R τ : Type*} [CommRing R]

lemma second_order (w z : R) (n : ℕ) :
    ∃ a : R, w^n - z^n - (w-z) * (n : R) * z^(n-1) = (w-z)^2 * a := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨w*a + (n : R)*z^(n-1), ?_⟩
    cases n with
    | zero =>
      simp only [Nat.cast_zero,pow_zero,mul_zero,zero_mul,sub_self] at ha
      simp only [Nat.cast_zero,zero_mul,add_zero,Nat.zero_add,pow_one,Nat.cast_one,mul_one,
        Nat.sub_self,pow_zero,sub_self]
      rw [mul_left_comm, ← ha, mul_zero]
    | succ n =>
      rw [Nat.succ_sub_one] at ha
      rw [Nat.succ_sub_one,Nat.succ_sub_one, pow_succ _ (n+1),pow_succ _ (n+1), Nat.cast_succ,
        mul_add ((w-z)^2),mul_left_comm ((w-z)^2), ← ha, pow_succ]
      ring

def rescale (a : τ → R) : MP τ R →+* MP τ R :=
  eval₂Hom C (fun i => C (a i)*X i)

lemma rescale_monomial (a : τ → R) (d : τ →₀ ℕ) (u : R) :
    rescale a (monomial d u) =
      C (d.prod fun i n => a i ^ n) * monomial d u := by
  rw [rescale,coe_eval₂Hom,eval₂_monomial,monomial_eq, map_finsuppProd]
  simp only [mul_pow,map_pow,Finsupp.prod_mul]
  ring

lemma coeff_rescale (a : τ → R) (d : τ →₀ ℕ) (Q : MP τ R) :
    (rescale a Q).coeff d = (d.prod fun i n => a i ^ n) * Q.coeff d := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial e u =>
    rw [rescale_monomial,coeff_C_mul,coeff_monomial]
    split
    · subst e; rfl
    simp
  | add A B ha hb => rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha,hb,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add]

end ABCHeight.Descent.Tangent
