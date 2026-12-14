import WittMeshChange

/-! # Visibility of the split coordinate on its highest axis -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {k : Type*} [Field k] {p b h : ℕ} [Fact p.Prime] {Q : MP k}

def axis (h : ℕ) (x : k) : ℕ → k := fun i => if i=h then x else 0

def Visible (h : ℕ) (P : MP k) (b : ℕ) (v : k) : Prop :=
  ∀ x : k, MvPolynomial.eval (axis h x) P = v*x^b

lemma split_visible (a b : ℕ) :
    Visible (a+b) ((left b (point p (a+b+1) k)).coeff (a+b)) 1 1 := by
  intro t
  let Z := WittVector.mk p (axis (a+b) t)
  have hz : truncate b Z = 0 := by
    apply TruncatedWittVector.ext
    intro i
    rw [coeff_truncate,TruncatedWittVector.coeff_zero]
    exact ite_eq_right (by have := i.isLt; omega : i.val ≠ a+b)
  have h0 : truncate b (partialSum b Z) = truncate b (0 : WittVector p k) := by
    simp [partialSum,map_sum,map_mul,map_pow,map_neg,hz]
  have hu : head b (partialSum b Z) = 0 := by
    rw [head_truncated h0 le_rfl,head,neg_zero,neg_eq_zero]
    ext1 j
    rw [coeff_init,zero_coeff,ite_self]
  change MvPolynomial.eval Z.coeff _ = _
  rw [read_left,left,hu,mul_zero,add_zero,one_mul,pow_one]
  exact ite_eq_left rfl

def testLine (h : ℕ) (k : Type*) [Field k] : MP k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C (fun t => if t=h then Polynomial.X else 0)

omit [Fact p.Prime] in
lemma visible_testLine [Infinite k] {v : k} (H : Visible h Q b v) :
    testLine h k Q = Polynomial.C v * Polynomial.X^b := by
  apply Polynomial.funext
  intro t
  have hh : (Polynomial.evalRingHom t).comp (testLine h k) = MvPolynomial.eval (axis h t) := by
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

omit [Fact p.Prime] in
lemma testLine_detects {Q : MP k} {b : ℕ} (hc : (testLine h k Q).coeff b ≠ 0) :
    Finsupp.single h b ∈ Q.support := by
  by_contra ht
  apply hc
  rw [MvPolynomial.as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun e he => ?_
  rw [testLine,MvPolynomial.eval₂Hom_monomial]
  by_cases hu : ∃ t ∈ e.support, t ≠ h
  · obtain ⟨t,ht',hneq⟩ := hu
    rw [Finsupp.prod,Finset.prod_eq_zero ht',mul_zero,Polynomial.coeff_zero]
    rw [ite_eq_right hneq,zero_pow (Finsupp.mem_support_iff.mp ht')]
  push Not at hu
  have he' : e = Finsupp.single h (e h) := by
    ext1 t
    by_cases h2 : t=h
    · rw [h2,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h2,Finsupp.notMem_support_iff.mp (fun hh => h2 (hu _ hh))]
  have hh : b ≠ e h := by
    intro hb
    exact ht (hb.symm ▸ (he' ▸ he : Finsupp.single h (e h) ∈ Q.support))
  rw [he']
  rw [Finsupp.prod_single_index (by simp),ite_eq_left rfl,
    Polynomial.coeff_C_mul_X_pow,ite_eq_right hh]

end ABCHeight.WittArc.Mesh
