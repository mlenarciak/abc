import WittFirstFill

/-! # The correcting monomial with a prescribed gap -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial
variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    {h q D d : ℕ}

lemma zero_block (h r D : ℕ) :
    GapSlots p (h+1) r D (Finsupp.single 0 r) (inverseTerm p 0 r : MP k) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have := mem_singleton.mp (Finsupp.support_single_subset hj)
    omega
  · rw [← X_pow_eq_monomial]
    exact inverseTerm_presents _ _
  · intro v
    refine ⟨Polynomial.C ((-v 0)^r),by simp,?_⟩
    intro t ht
    rw [Polynomial.eval_C,inverseTerm_eval,← mul_pow]
    have neg0 (A : WittVector p k) : (-A).coeff 0 = -A.coeff 0 :=
      map_neg (WittVector.constantCoeff : WittVector p k →+* k) A
    simp only [inverseSum,sum_range_one,pow_zero,zero_add,pow_one,one_mul,neg0,WittVector.coeff_mk]
    rw [mul_neg,← mul_assoc,mul_inv_cancel₀ ht,one_mul]

lemma highest_block (h r : ℕ) :
    GapSlots p (h+1) ((h+1)*p^h*r) (p^h)
      (Finsupp.single h r) (inverseTerm p h r : MP k) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have := mem_singleton.mp (Finsupp.support_single_subset hj)
    omega
  · rw [← X_pow_eq_monomial]
    exact inverseTerm_presents _ _
  · simpa only [inverseTerm,pow_one] using (inverseTerm_gap (p := p) (k := k) h).pow r

lemma correct_block (hh : 0 < h) (hd : d ≤ h) (hq : p^d ∣ q)
    (hc : p^h ≤ lowerCapacity p h q) :
    ∃ (e : Exp) (R : MP k), GapSlots p h (p^h) (p^d) e R ∧
        wt p e ≤ q := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rcases Nat.eq_or_lt_of_le hd with rfl|hd'
  · have hpos : 0 < q := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hc
      simp [lowerCapacity] at hc
      exact (Fact.out : p.Prime).ne_zero hc
    refine ⟨_,_,zero_block b _ _,?_⟩
    rw [slot_weight,pow_zero,one_mul]
    exact Nat.le_of_dvd hpos hq
  · exact fill_capacity (Nat.le_of_lt_succ hd') hq (pow_dvd_pow _ (Nat.le_succ b)) hc

lemma opposite_block (hh : 0 < h) (hd : d ≤ h) (hq : p^d ∣ q)
    (hc : p^h ≤ lowerCapacity p h q) :
    ∃ (e : Exp) (R : MP k), GapSlots p h ((h+1)*p^h) (p^d) e R ∧
        wt p e ≤ p^h+q := by
  obtain ⟨e,R,H,hq'⟩ := correct_block (k := k) hh hd hq hc
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hv := (inverseTerm_gap (p := p) (k := k) b).pow_char 1
  rw [pow_one,mul_assoc,← pow_succ] at hv
  have H' : GapSlots p (b+1) ((b+1)*p^(b+1)) (p^(b+1))
      (Finsupp.single b p) (inverseTerm p b p : MP k) := by
    refine ⟨(highest_block (p := p) (k := k) b p).fits,?_,?_⟩
    · rw [← X_pow_eq_monomial]
      exact inverseTerm_presents _ _
    · simpa only [inverseTerm,pow_one] using hv
  have hm := (H'.mono le_rfl (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hd)).mul H
  rw [← Nat.succ_mul] at hm
  refine ⟨_,_,hm,?_⟩
  rw [wt_add,slot_weight,← pow_succ]
  exact Nat.add_le_add_left hq' _

end ABCHeight.WittArc
