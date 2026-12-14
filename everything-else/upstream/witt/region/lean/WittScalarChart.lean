import WittScalarPivot

/-! # The prescribed pure power on the leading chart -/

noncomputable section
namespace ABCHeight.WittArc.Scalar

open Finset MvPolynomial Mesh Filter
variable {k : Type*} [Field k] [Infinite k] {p h j N i q v D : ℕ}
    [Fact p.Prime] [CharP k p] {I : Finset ℕ} {d : Exp} {A Q : MP k}

omit [Infinite k] [Fact p.Prime] [CharP k p] in
lemma strip_last (hA : Box (h+1) p q A) (hq : q < D) :
    layer p (A-X 0^D) D = -(X 0^D) := by
  ext e
  rw [coeff_layer,coeff_sub,coeff_neg]
  by_cases hw : wt p e = D
  · have hn : e ∉ A.support := fun he => (hA _ he).2.not_gt (hq.trans_eq hw.symm)
    rw [ite_eq_left hw,notMem_support_iff.mp hn,zero_sub]
  rw [ite_eq_right hw,coeff_X_pow,ite_eq_right,neg_zero]
  intro he
  rw [← he,slot_weight,pow_zero,one_mul] at hw
  exact hw rfl

lemma scalar_data (hA : Box (h+1) p q A) (hq : q < D) :
    let Q := A-X 0^D
    Box (h+1) p D Q ∧
    Active (weights p Q) (chart p h Q) D 0 ∧
    (∀ u : EndTerm, Active (weights p Q) (chart p h Q) u.1 u.2 →
        u = ⟨D,0⟩ ∨ u.1 ≤ q) := by
  let Q := A-X 0^D
  have hX := (Box.var (k := k) p (Nat.succ_pos h)).pow D
  rw [pow_zero,one_mul] at hX
  have hQ : Box (h+1) p D Q := (hA.mono hq.le).sub hX
  have hf : ∀ e ∈ Q.support, Fits (h+1) e := fun _ h => (hQ _ h).1
  have he : chart p h Q D = -1 := by
    apply MvPolynomial.funext
    intro w
    change eval (WittVector.mk p w).coeff _ = _
    rw [chart_eval hf,show layer p Q D = _ from strip_last hA hq,
      map_neg,map_pow,eval_X,B_zero,one_pow,map_neg,map_one]
  have hw : D ∈ weights p Q := by
    have hu : Finsupp.single 0 D ∈ (layer p Q D).support := by
      rw [show layer p Q D = _ from strip_last hA hq,support_neg,support_X_pow]
      exact mem_singleton_self _
    obtain ⟨hm,hd⟩ := (mem_layer ..).mp hu
    exact mem_image.mpr ⟨_,hm,hd⟩
  refine ⟨hQ,⟨hw,?_⟩,?_⟩
  · simp [show chart p h (A-X 0^D) D = -1 from he]
  rintro ⟨i,e⟩ ⟨hi,he'⟩
  change i ∈ weights p Q at hi
  change e ∈ (chart p h Q i).support at he'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  rcases mem_union.mp (MvPolynomial.support_sub ℕ A (X 0^D) hx) with ha|hb
  · exact Or.inr (hA _ ha).2
  rw [support_X_pow,mem_singleton] at hb
  subst x
  rw [slot_weight,pow_zero,one_mul,he,support_neg,support_one,mem_singleton] at he'
  subst e
  left
  rw [slot_weight,pow_zero,one_mul]

lemma universal (hA : Box (h+1) p q A) (hQ : Box (h+1) p v Q)
    (he : ∀ Z T : WittVector p k, Z + T + p*Z*T = 0 →
      eval Z.coeff A - eval T.coeff Q = Z.coeff 0 ^ D)
    (hq : q < D) (hc : lowerCapacity p (h+1) j < D)
    (hj : j ≤ q) {s : ℕ} (hr : D ≤ p^s)
    (hbin : ¬ p ∣ (p^s-D+q).choose (q-j)) :
    D+j ≤ q+v := by
  let P := A-X 0^D
  have he' : OnInverse p P Q := by
    intro Z T ht
    rw [show P=A-X 0^D from rfl,map_sub,map_pow,eval_X,← he Z T ht,sub_sub_cancel]
  obtain ⟨hp,ha,hu⟩ := scalar_data hA hq
  have hf : ∀ e ∈ P.support, Fits (h+1) e := fun _ h => (hp _ h).1
  have hm := chart_opposite hf (fun e he => (hQ e he).2) he'
  obtain ⟨N,⟨i,d,hl⟩,ht,hN⟩ := ((leading_eventually p
    (I := weights p P) (f := chart p h P) ⟨D,0,ha⟩).and
    ((endSize_eventually p (weights p P) (chart p h P)).and (tailSize_eventually p (weights p P) (chart p h P)))).exists
  exact full_charge hl hm ht hN hf ha hu hq hc hj hr hbin

end ABCHeight.WittArc.Scalar
