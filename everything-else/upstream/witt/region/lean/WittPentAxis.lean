import WittPentChart

/-! # The restriction to the highest axis and its change under inversion -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector Finset
variable {k : Type*} [Field k] {p b n m : ℕ} [Fact p.Prime] {P Q : MP k}

def axis (x : k) : ℕ → k := fun i => if i=3 then x else 0

def Visible (P : MP k) (b : ℕ) (v : k) : Prop :=
  ∀ x : k, MvPolynomial.eval (axis x) P = v*x^b

variable [CharP k p]

lemma visible_inverse {v : k} (H : Presents p P Q) (hP : Cost p n P)
    (h : Visible P b v) : Visible Q b (v*(-1)^b) := by
  intro t
  let V := WittVector.mk p (axis t)
  have he : B (-V) * (1+verschiebung V) = 1 := by
    simpa only [map_neg,sub_neg_eq_add] using B_mul (-V)
  have hv : (1+verschiebung V : WittVector p k).coeff 0 = 1 := by
    rw [add_coeff_zero,one_coeff_zero,verschiebung_coeff_zero,add_zero]
  have hB := H _ _ (B_zero _) hv he
  simp only [principal_succ] at hB
  have hh : ∀ i < 4, (B (-V)).coeff (i+1) = axis (-t) i := by
    intro i hi
    have hl : ∀ j < i, (0 : WittVector p k).coeff j = V.coeff j := by
      intro j hj
      rw [WittVector.zero_coeff]
      exact (ite_eq_right (by omega : j ≠ 3)).symm
    have ha := sub_low_zero (0:WittVector p k) V i hl
    have hd := sub_coeff_eq (0:WittVector p k) V i hl
    rw [zero_sub] at ha hd
    have hb : B (0 : WittVector p k) = 1 := by
      simpa only [map_zero,sub_zero,mul_one] using B_mul (0 : WittVector p k)
    have hc := B_coeff_diff (-V) 0 i (fun j hj => by rw [ha j hj,WittVector.zero_coeff])
    rw [hb,one_coeff_eq_of_pos _ _ _ (Nat.succ_pos _),sub_zero,hd,
      WittVector.zero_coeff,sub_zero,zero_sub] at hc
    rw [hc]
    by_cases hj : i = 3 <;> simp [V,axis,hj]
  change MvPolynomial.eval V.coeff Q = _
  rw [← hB,Box.agree hP hh,h,neg_eq_neg_one_mul,mul_pow,mul_assoc]

def testLine (k : Type*) [Field k] : MP k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun t => if t=3 then Polynomial.X else 0)

omit [Fact p.Prime] [CharP k p] in
lemma visible_testLine [Infinite k] {v : k} (H : Visible Q b v) :
    testLine k Q = Polynomial.C v * Polynomial.X^b := by
  apply Polynomial.funext
  intro t
  have hh : (Polynomial.evalRingHom t).comp (testLine k) = MvPolynomial.eval (axis t) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [testLine]
    · intro i
      rw [RingHom.comp_apply,testLine,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,axis]
      split
      · exact Polynomial.eval_X
      · exact map_zero _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    ← Polynomial.coe_evalRingHom,← RingHom.comp_apply,hh,H]

omit [Fact p.Prime] [CharP k p] in
lemma testLine_detects {Q : MP k} {b : ℕ} (h : (testLine k Q).coeff b ≠ 0) :
    Finsupp.single 3 b ∈ Q.support := by
  by_contra ht
  apply h
  rw [MvPolynomial.as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun e he => ?_
  rw [testLine,MvPolynomial.eval₂Hom_monomial]
  by_cases hu : ∃ t ∈ e.support, t ≠ 3
  · obtain ⟨t,ht',hneq⟩ := hu
    rw [Finsupp.prod,Finset.prod_eq_zero ht',mul_zero,Polynomial.coeff_zero]
    rw [ite_eq_right hneq,zero_pow (Finsupp.mem_support_iff.mp ht')]
  push Not at hu
  have he' : e = Finsupp.single 3 (e 3) := by
    ext1 t
    by_cases h2 : t=3
    · rw [h2,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h2,Finsupp.notMem_support_iff.mp (fun hh => h2 (hu _ hh))]
  have hh : b ≠ e 3 := by
    intro hb
    exact ht (hb.symm ▸ (he' ▸ he : Finsupp.single 3 (e 3) ∈ Q.support))
  rw [he']
  rw [Finsupp.prod_single_index (by simp),ite_eq_left rfl,
    Polynomial.coeff_C_mul_X_pow,ite_eq_right hh]

end ABCHeight.WittArc.Pent
