import ABCHeight.Descent.Admissible

/-!
# Multivariate Hasse coefficients in arbitrary characteristic

Only two facts about the binomial multipliers are needed. They are
natural numbers, and they equal one when the two exponents have
disjoint support.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {K σ : Type*} [CommRing K]

def jet : MP σ K →+* MP σ (MP σ K) :=
  eval₂Hom (C.comp C) (fun i => C (X i)+X i)

def hasse (β : σ →₀ ℕ) (A : MP σ K) : MP σ K := (jet A).coeff β

lemma hasse_add (β : σ →₀ ℕ) (A B : MP σ K) :
    hasse β (A+B) = hasse β A + hasse β B := by
  rw [hasse,map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  rfl

lemma hasse_const (d β : σ →₀ ℕ) (c : K) :
    (hasse β (C c)).coeff d = (C c).coeff (d+β) := by
  classical
  rw [hasse,jet,eval₂Hom_C,RingHom.comp_apply,coeff_C,coeff_C]
  by_cases hb : β = 0
  · rw [hb,ite_eq_left rfl,coeff_C,add_zero]
  have hn : d + β ≠ 0 := fun h => hb ((Finsupp.add_eq_zero_iff d β).mp h).2
  rw [ite_eq_right (Ne.symm hb),ite_eq_right (Ne.symm hn)]
  simp

lemma hasse_mul_X [DecidableEq σ] (d β : σ →₀ ℕ) (P : MP σ K) (i : σ) :
    (hasse β (P*X i)).coeff d =
      (if i ∈ d.support then (hasse β P).coeff (d-Finsupp.single i 1) else 0) +
      (if i ∈ β.support then (hasse (β-Finsupp.single i 1) P).coeff d else 0) := by
  rw [hasse,map_mul,show jet (X i : MP σ K) = C (X i) + X i by simp [jet],mul_add,
    AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_comm (jet P) (C _),coeff_C_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    coeff_X_mul',coeff_mul_X']
  split <;> split <;> simp [hasse]

lemma pred_left {d : σ →₀ ℕ} (β : σ →₀ ℕ) {i : σ} (h : i ∈ d.support) :
    d - Finsupp.single i 1 + β + Finsupp.single i 1 = d+β := by
  rw [add_right_comm,tsub_add_cancel_of_le]
  exact Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))

lemma pred_right (d : σ →₀ ℕ) {β : σ →₀ ℕ} {i : σ} (h : i ∈ β.support) :
    d + (β - Finsupp.single i 1) + Finsupp.single i 1 = d+β := by
  rw [add_assoc,tsub_add_cancel_of_le]
  exact Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))

lemma monomial_multiple (m : σ →₀ ℕ) (a : K) :
    ∀ d β : σ →₀ ℕ, ∃ t : ℕ, (hasse β (monomial m a)).coeff d =
      t • (monomial m a).coeff (d+β) := by
  classical
  refine MvPolynomial.induction_on_monomial (motive:=fun P : MP σ K =>
    ∀ d β : σ →₀ ℕ, ∃ t : ℕ, (hasse β P).coeff d = t • P.coeff (d+β)) ?_ ?_ m a
  · intro c d β
    exact ⟨1,by rw [one_smul,hasse_const]⟩
  intro P i ih d β
  obtain ⟨l,hl⟩ := ih (d-Finsupp.single i 1) β
  obtain ⟨r,hr⟩ := ih d (β-Finsupp.single i 1)
  have he (hd : i ∈ d.support) :
      P.coeff (d-Finsupp.single i 1+β) = (P*X i).coeff (d+β) := by
    rw [← pred_left β hd,coeff_mul_X]
  have hf (hb : i ∈ β.support) :
      P.coeff (d+(β-Finsupp.single i 1)) = (P*X i).coeff (d+β) := by
    rw [← pred_right d hb,coeff_mul_X]
  refine ⟨(if i ∈ d.support then l else 0)+(if i ∈ β.support then r else 0),?_⟩
  rw [hasse_mul_X,add_smul]
  congr 1
  · split
    · next hd => rw [hl,he hd]
    simp
  split
  · next hb => rw [hr,hf hb]
  simp

theorem hasse_multiple (P : MP σ K) (d β : σ →₀ ℕ) :
    ∃ t : ℕ, (hasse β P).coeff d = t • P.coeff (d+β) := by
  classical
  have he : (hasse β P).coeff d =
      (hasse β (monomial (d+β) (P.coeff (d+β)))).coeff d := by
    conv => lhs; rw [P.as_sum,hasse,map_sum,coeff_sum,coeff_sum]
    apply Finset.sum_eq_single (d+β)
    · intro m _ hn
      obtain ⟨t,ht⟩ := monomial_multiple m (P.coeff m) d β
      rw [coeff_monomial,ite_eq_right hn,smul_zero] at ht
      exact ht
    intro hn
    simp [notMem_support_iff.mp hn]
  obtain ⟨t,ht⟩ := monomial_multiple (d+β) (P.coeff (d+β)) d β
  rw [coeff_monomial,ite_eq_left rfl] at ht
  exact ⟨t,he.trans ht⟩

end ABCHeight.Descent.Tangent
