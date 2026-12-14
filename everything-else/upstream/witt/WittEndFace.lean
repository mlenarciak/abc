import WittEndTail

/-!
# The polynomial left after the two coefficient extractions

The least x-exponent on the selected face occurs exactly once. Every
term is divisible by the same powers of X and X+1, so their product
divides this nonzero polynomial.
-/

noncomputable section
namespace ABCHeight.WittArc

open Polynomial

variable {k : Type*} [Field k] {p : ℕ} {I : Finset ℕ}
    {f : ℕ → MP k} {n m N i : ℕ} {d : Exp}

theorem end_wt_split (p : ℕ) (d : Exp) : wt p d = d 0 + tailWt p d := by
  have h : (∑ j ∈ d.support, if j = 0 then d j else 0) = d 0 := by
    rw [Finset.sum_ite_eq']
    by_cases hz : d 0 = 0 <;> simp [Finsupp.mem_support_iff,hz]
  unfold wt tailWt
  rw [Finsupp.sum,Finsupp.sum,← h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0 <;> simp [hj]

theorem end_tail_eq {e : Exp} (h : ∀ j, 0 < j → e j = d j) (p : ℕ) :
    tailWt p e = tailWt p d := by
  unfold tailWt
  rw [Finsupp.sum_of_support_subset e (Finset.subset_union_left (s₂ := d.support)) _
      (by intros; simp),
    Finsupp.sum_of_support_subset d (Finset.subset_union_right (s₁ := e.support)) _
      (by intros; simp)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0
  · simp [hj]
  · rw [h j (Nat.pos_of_ne_zero hj)]

theorem Leading.endFace_data (hl : Leading p N I f i d) {u : EndTerm}
    (hu : u ∈ endFace p N I f i d) :
    i ≤ u.1 ∧ tailWt p u.2 = tailWt p d ∧
    Index p i d = u.1 + p * (u.2 0) + p * tailWt p d := by
  obtain ⟨⟨ha,hI⟩,ht⟩ := endFace_mem.mp hu
  obtain ⟨he,hi⟩ := ((hl.2 _ _ ha).2 hI).2 ht
  have hP := end_tail_eq he p
  refine ⟨hi,hP,?_⟩
  rw [← hI,Index,end_wt_split,hP,mul_add,add_assoc]

variable [Fact p.Prime]

theorem Leading.endFace_unique (hl : Leading p N I f i d) {u : EndTerm}
    (hu : u ∈ endFace p N I f i d) (hi : u.1 = i) : u = ⟨i,d⟩ := by
  rcases u with ⟨r,e⟩
  change r = i at hi
  subst r
  obtain ⟨⟨ha,hI⟩,ht⟩ := endFace_mem.mp hu
  have he : ∀ j, 0 < j → e j = d j := (((hl.2 _ _ ha).2 hI).2 ht).1
  have h0 : e 0 = d 0 := by
    have hh : i + p * wt p e = i + p * wt p d := hI
    have hw := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_left_cancel hh)
    rw [end_wt_split,end_wt_split,end_tail_eq he] at hw
    exact Nat.add_right_cancel hw
  have heq : e = d := by
    ext j
    cases j with
    | zero => exact h0
    | succ j => exact he _ (Nat.succ_pos j)
  rw [heq]

def endPoly (p N : ℕ) (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) : Polynomial k :=
  ∑ u ∈ endFace p N I f i d, X^u.1 * (C ((f u.1).coeff u.2) * (1+X^p)^(u.2 0))

theorem Leading.endPoly_coeff (hl : Leading p N I f i d) :
    (endPoly p N I f i d).coeff i = (f i).coeff d := by
  have hi : (⟨i,d⟩ : EndTerm) ∈ endFace p N I f i d :=
    endFace_mem.mpr ⟨⟨hl.1,rfl⟩,rfl⟩
  rw [endPoly,finsetSum_coeff,Finset.sum_eq_single_of_mem _ hi]
  · dsimp only
    rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    simp [zero_pow (Fact.out : p.Prime).pos.ne']
  · intro u hu hne
    have hlt : i < u.1 := lt_of_le_of_ne (hl.endFace_data hu).1
      (fun he => hne (hl.endFace_unique hu he.symm))
    rw [coeff_X_pow_mul',ite_eq_right (not_le_of_gt hlt)]

theorem Leading.endPoly_ne (hl : Leading p N I f i d) : endPoly p N I f i d ≠ 0 := by
  intro hz
  have h := hl.endPoly_coeff
  rw [hz,coeff_zero] at h
  exact MvPolynomial.mem_support_iff.mp hl.1.2 h.symm

theorem Leading.endPoly_dvd [CharP k p] (hl : Leading p N I f i d)
    (hn : ∀ i ∈ I, i ≤ n) :
    X^i * (1+X)^(Index p i d - n - p*tailWt p d) ∣ endPoly p N I f i d := by
  apply Finset.dvd_sum
  intro u hu
  obtain ⟨hi,_,hidx⟩ := hl.endFace_data hu
  have hu' := hn u.1 (endFace_mem.mp hu).1.1.1
  apply mul_dvd_mul (pow_dvd_pow _ hi)
  apply dvd_mul_of_dvd_right
  have hpow : (1 + X^p : Polynomial k) = (1+X)^p := by
    rw [← frobenius_def p (1+X : Polynomial k),map_add,map_one,frobenius_def]
  rw [hpow,← pow_mul]
  exact pow_dvd_pow _ (by omega)

theorem Leading.endPoly_upper [Infinite k] [CharP k p] (hl : Leading p N I f i d)
    (hm : Opposite p I f m) (hN : endSize p I f N) :
    (endPoly p N I f i d).natDegree ≤ m := by
  obtain ⟨P,hP,hval⟩ := hl.axis_value hm hN
  have he : endPoly p N I f i d = P := by
    apply Polynomial.funext
    intro x
    rw [endPoly,eval_finsetSum,hval]
    apply Finset.sum_congr rfl
    intro u _
    simp only [eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_one,mul_assoc]
  rwa [he]

end ABCHeight.WittArc
