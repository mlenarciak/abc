import ABCHeight.Descent.Hasse

/-!
# Disjoint extraction witnesses and commutation with translations
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open MvPolynomial

variable {K σ : Type*} [CommRing K]

def Separate (d β : σ →₀ ℕ) : Prop := ∀ i, d i = 0 ∨ β i = 0

lemma Separate.mono {d β e η : σ →₀ ℕ} (h : Separate d β) (he : e ≤ d) (hη : η ≤ β) :
    Separate e η := by
  intro i
  exact (h i).imp (fun hi => Nat.eq_zero_of_le_zero ((he i).trans_eq hi))
    (fun hi => Nat.eq_zero_of_le_zero ((hη i).trans_eq hi))

theorem hasse_disjoint (P : MP σ K) (d β : σ →₀ ℕ) (h : Separate d β) :
    (hasse β P).coeff d = P.coeff (d+β) := by
  classical
  induction P using MvPolynomial.induction_on generalizing d β with
  | C c => exact hasse_const _ _ _
  | add A B ha hb =>
    rw [hasse_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ha _ _ h,hb _ _ h,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | mul_X A i ih =>
    rw [hasse_mul_X]
    by_cases hd : i ∈ d.support
    · have hb : i ∉ β.support := Finsupp.notMem_support_iff.mpr
        ((h i).resolve_left (Finsupp.mem_support_iff.mp hd))
      rw [ite_eq_left hd,ite_eq_right hb,add_zero,ih _ _ (h.mono tsub_le_self le_rfl),
         ← pred_left β hd,coeff_mul_X]
    rw [ite_eq_right hd,zero_add]
    by_cases hb : i ∈ β.support
    · rw [ite_eq_left hb,ih _ _ (h.mono le_rfl tsub_le_self),
        ← pred_right d hb,coeff_mul_X]
    rw [ite_eq_right hb,coeff_mul_X',ite_eq_right]
    simp [Finsupp.notMem_support_iff.mp hd,Finsupp.notMem_support_iff.mp hb]

lemma hasse_origin {P : MP σ K} {β d : σ →₀ ℕ} (h : d ∈ (hasse β P).support) :
    d+β ∈ P.support := by
  rw [mem_support_iff] at h ⊢
  obtain ⟨t,ht⟩ := hasse_multiple P d β
  intro he
  exact h (ht.trans (by rw [he,smul_zero]))

lemma jet_shift (w : σ → ℕ) (c : K) (P : MP σ (Polynomial K)) :
    jet (shift w c P) = MvPolynomial.map (shift w c) (jet P) := by
  suffices jet.comp (shift w c) = (MvPolynomial.map (shift w c)).comp jet by
    exact DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a; simp [jet,shift]
  intro i
  simp [jet,shift]
  ring

lemma hasse_shift (w : σ → ℕ) (c : K) (β : σ →₀ ℕ) (P : MP σ (Polynomial K)) :
    hasse β (shift w c P) = shift w c (hasse β P) := by
  rw [hasse,jet_shift,coeff_map,hasse]

end ABCHeight.Descent.Tangent
