import WittFourBox

/-! # The three inverse coordinates and their leading gaps -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
variable {p n m j : ℕ} {k : Type*} [Field k] {P : MP k}

lemma SlotBound.cancel_zero (h : SlotBound p n ((-X 0)^j * P)) (hm : n ≤ j+m) :
    SlotBound p m P := by
  intro e he
  have hh : Finsupp.single 0 j + e ∈ ((-X 0)^j * P).support := by
    rw [mem_support_iff,neg_pow,X_pow_eq_monomial,
      show (-1 : MP k)^j = C ((-1 : k)^j) by simp,mul_assoc,coeff_C_mul,
      coeff_monomial_mul,one_mul]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (mem_support_iff.mp he)
  obtain ⟨hu,hv⟩ := h _ hh
  rw [wt_shift] at hv
  refine ⟨?_,by omega⟩
  intro i hi
  exact hu i (by rw [Finsupp.support_add_eq_union]; exact mem_union_right _ hi)

variable [Fact p.Prime] [CharP k p]

def oppCoord (p : ℕ) [Fact p.Prime] (t : ℕ) : MP k := inverseTerm p t 1

omit [CharP k p] in
lemma oppCoord_zero : (oppCoord p 0 : MP k) = -X 0 := by
  have hu (Z : WittVector p (MP k)) : (-Z).coeff 0 = -Z.coeff 0 :=
    map_neg (WittVector.constantCoeff : WittVector p (MP k) →+* MP k) _
  simp [oppCoord,inverseTerm,inverseSum,hu]

lemma oppCoord_presents (p : ℕ) [Fact p.Prime] [CharP k p] (t : ℕ) :
    Presents p (X t : MP k) (oppCoord p t) := by
  simpa only [pow_one,oppCoord] using (inverseTerm_presents (k := k) (p := p) t 1)

variable [Infinite k]

lemma oppCoord_bound (hj : j < 3) : SlotBound p ((j+1)*p^j) (oppCoord p j : MP k) := by
  intro e he
  refine ⟨fun i hi => (inverseTerm_fits j 1 he i hi).trans_le hj,?_⟩
  simpa only [mul_one] using inverseTerm_weight j 1 e he

lemma oppCoord_gap (hj : j < 3) :
    SlotBound p (j*p^j) ((oppCoord p j : MP k) - (oppCoord p 0)^((j+1)*p^j)) := by
  intro e he
  have hfit : Fits 3 e := by
    by_cases hc : e ∈ (oppCoord p j : MP k).support
    · exact (oppCoord_bound hj _ hc).1
    have hh : e ∈ ((oppCoord p 0 : MP k)^((j+1)*p^j)).support := by
      by_contra ht
      rw [mem_support_iff] at he
      exact he (by simp [notMem_support_iff.mp hc,notMem_support_iff.mp ht])
    exact ((oppCoord_bound (by decide : 0 < 3)).pow _ _ hh).1
  have hv := (zero_block (k := k) (p := p) 0 ((j+1)*p^j) (p^j)).val
  have hg := inverseTerm_gap (p := p) (k := k) j
  have hb := hg.cancel hv (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  rw [Nat.succ_mul,Nat.add_sub_cancel] at hb
  refine ⟨hfit,hb e ?_⟩
  simpa only [oppCoord,inverseTerm,pow_one,Nat.succ_mul] using he

end ABCHeight.WittArc
