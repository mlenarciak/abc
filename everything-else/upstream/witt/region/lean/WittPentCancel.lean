import WittPentSeedCost

/-! # Removing the common denominator from a proved bound -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open MvPolynomial Finset
open scoped Pointwise

variable {k : Type*} [Field k] {p b n m a : ℕ} {P : MP k}

lemma cancel_binomial (ha : p*b < a)
    (H : Box p n (((X 0)^a+(X 1)^b)*P)) (hm : n ≤ a+m) :
    Box p m P := by
  classical
  intro d hd
  by_contra hbad
  let S := P.support.filter fun e => ¬ (Fits 4 e ∧ wt p e ≤ m)
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (wt p) ⟨d,mem_filter.mpr ⟨hd,hbad⟩⟩
  obtain ⟨hem,hfail⟩ := mem_filter.mp he
  let f := Finsupp.single 0 a + e
  have hh : f ∈ ((X 0)^a*P).support := by
    rw [mem_support_iff,X_pow_eq_monomial]
    unfold f
    rw [coeff_monomial_mul,one_mul]
    exact mem_support_iff.mp hem
  have hfe : wt p f = a+wt p e := by
    unfold f; rw [wt_add,slot_weight,pow_zero,one_mul]
  have hi : f ∉ ((X 1)^b*P).support := by
    intro ht
    obtain ⟨g,hg,u,hu,hgu⟩ := Finset.mem_add.mp (support_mul _ _ ht)
    rw [support_X_pow,mem_singleton] at hg
    subst g
    have hu' := congrArg (wt p) hgu
    rw [wt_add,slot_weight,pow_one,hfe] at hu'
    have hmem : u ∈ S := by
      refine mem_filter.mpr ⟨hu,?_⟩
      rintro ⟨hf,hle⟩
      refine hfail ⟨?_,by omega⟩
      intro i hi
      by_cases h : i=1
      · omega
      have hv : i ∈ f.support := by
        unfold f
        rw [Finsupp.support_add_eq_union]
        exact mem_union_right _ hi
      rw [← hgu,Finsupp.support_add_eq_union] at hv
      have he := (mem_union.mp hv).resolve_left fun h' =>
        h (mem_singleton.mp (Finsupp.support_single_subset h'))
      exact hf _ he
    have := hmax u hmem
    omega
  have hmem : f ∈ (((X 0)^a+(X 1)^b)*P).support := by
    rw [add_mul,mem_support_iff]
    change ((X 0)^a*P).coeff f + ((X 1)^b*P).coeff f ≠ 0
    rw [notMem_support_iff.mp hi,add_zero]
    exact mem_support_iff.mp hh
  obtain ⟨hf,hle⟩ := H f hmem
  refine hfail ⟨?_,by omega⟩
  intro i hi
  exact hf i (by unfold f; rw [Finsupp.support_add_eq_union]; exact mem_union_right _ hi)

variable [Fact p.Prime] [CharP k p]

lemma cancel_first (H : Cost p n (((lowU p)^p)^p*P)) (hm : n ≤ 2*p^2+m) :
    Cost p m P := by
  have hp := pow_pos (Fact.out : p.Prime).pos 3
  rw [lowU,z0,← pow_mul,← sq p,add_pow_char_pow,← pow_mul (X 0),← pow_mul (X 0),add_comm] at H
  apply cancel_binomial _ H
  · have := Nat.mul_le_mul_left p hm
    nlinarith
  · nlinarith

omit [Fact p.Prime] [CharP k p] in
lemma cancel_middle (H : Cost p n (((X 1)^p)^p*P)) (hm : n ≤ p^2+m) :
    Cost p m P := by
  rw [← pow_mul,← sq p] at H
  exact H.monomial_cancel (by rw [pow_one]) hm

end ABCHeight.WittArc.Pent
