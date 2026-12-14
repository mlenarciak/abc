import WittPentBox

/-! # Weighted coordinate bounds under Witt addition and subtraction -/

noncomputable section
namespace ABCHeight.WittArc.Pent

open WittVector Finset
variable {p n : ℕ} {k : Type*} [Field k] {P : MP k}

def cut4 (v : ℕ → k) : ℕ → k := fun j => if j < 4 then v j else 0
def dilate (t : k) (p : ℕ) (v : ℕ → k) : ℕ → k := fun j => t⁻¹^(p^j)*v j

lemma Box.at_cut (H : Box p n P) (v : ℕ → k) :
    MvPolynomial.eval (cut4 v) P = MvPolynomial.eval v P := by
  have he : trim 4 P = P := by
    classical
    unfold trim
    rw [filter_eq_self.mpr (fun d hd => (H d hd).1)]
    ext d
    rw [coeff_selectTerms]
    split
    · rfl
    · exact (MvPolynomial.notMem_support_iff.mp ‹d ∉ P.support›).symm
  exact (eval_trim 4 P v).symm.trans (congrArg (MvPolynomial.eval v) he)

open Polynomial

lemma Box.reversal (H : Box p n P) (v : ℕ → k) :
    ∃ B : Polynomial k, ∀ t : k, t ≠ 0 →
      B.eval t = t^n * MvPolynomial.eval (dilate t p v) P := by
  refine ⟨∑ e ∈ P.support, C (P.coeff e * ∏ j ∈ e.support, v j ^ e j) * X^(n-wt p e),?_⟩
  intro t ht
  rw [eval_finsetSum,MvPolynomial.eval_eq,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [dilate,mul_pow,← pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum]
  have hw : (∑ j ∈ e.support, p^j * e j) = wt p e := rfl
  rw [hw,inv_pow]
  have hc : t^n * (t^wt p e)⁻¹ = t^(n-wt p e) := by
    rw [← pow_sub₀ _ ht (H e he).2]
  conv_rhs => rw [mul_left_comm _ (P.coeff e),← mul_assoc _ _ (∏ j ∈ _, _),hc]
  ring

variable [Fact p.Prime] [CharP k p] [Infinite k] {U V : WittVector p (MP k)}

def Small (n : ℕ) (U : WittVector p (MP k)) : Prop :=
  ∀ j, Box p (n*p^j) (U.coeff j)

def readAt (U : WittVector p (MP k)) (v : ℕ → k) := WittVector.map (MvPolynomial.eval v) U

omit [CharP k p] [Infinite k] in
lemma Small.cut (H : Small n U) (v : ℕ → k) : readAt U (cut4 v) = readAt U v := by
  ext1 j
  exact (H j).at_cut v

omit [Infinite k] in
lemma Small.reverse (H : Small n U) (v : ℕ → k) :
    ∃ B : WittVector p (Polynomial k), ∀ t : k, t ≠ 0 →
      WittVector.map (evalRingHom t) B = teichmuller p (t^n) * readAt U (dilate t p v) := by
  choose B hB using fun j => (H j).reversal v
  refine ⟨WittVector.mk p B,?_⟩
  intro t ht
  ext1 j
  rw [scale_coeff,← pow_mul]
  exact hB j t ht

lemma Small.of_reverse
    (hc : ∀ v, readAt U (cut4 v) = readAt U v)
    (hr : ∀ v, ∃ B : WittVector p (Polynomial k), ∀ t : k, t ≠ 0 →
      WittVector.map (evalRingHom t) B = teichmuller p (t^n) * readAt U (dilate t p v)) :
    Small n U := by
  intro j e he
  constructor
  · have hh : trim 4 (U.coeff j) = U.coeff j := by
      apply MvPolynomial.funext
      intro v
      rw [eval_trim]
      exact congrArg (fun W => WittVector.coeff W j) (hc v)
    exact mem_trim _ _ (by rwa [hh])
  · apply degree_by_reversal _ e he
    intro v
    obtain ⟨B,hB⟩ := hr v
    refine ⟨B.coeff j,?_⟩
    intro t ht
    have hh := congrArg (fun W => WittVector.coeff W j) (hB t ht)
    rw [scale_coeff,← pow_mul] at hh
    exact hh

lemma Small.add (H : Small n U) (K : Small n V) : Small n (U+V) := by
  apply Small.of_reverse
  · intro v
    have hu := H.cut v
    have hv := K.cut v
    unfold readAt at *
    rw [map_add,map_add,hu,hv]
  · intro v
    obtain ⟨A,hA⟩ := H.reverse v
    obtain ⟨B,hB⟩ := K.reverse v
    refine ⟨A+B,fun t ht => ?_⟩
    rw [map_add,hA t ht,hB t ht,← mul_add]
    unfold readAt
    rw [map_add]

lemma Small.neg (H : Small n U) : Small n (-U) := by
  apply Small.of_reverse
  · intro v
    have hu := H.cut v
    unfold readAt at *
    rw [map_neg,map_neg,hu]
  · intro v
    obtain ⟨A,hA⟩ := H.reverse v
    refine ⟨-A,fun t ht => ?_⟩
    rw [map_neg,hA t ht]
    unfold readAt
    rw [map_neg,mul_neg]

lemma Small.sub (H : Small n U) (K : Small n V) : Small n (U-V) := by
  rw [sub_eq_add_neg]
  exact H.add K.neg

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Small.tail (H : Small n U) : Small (n*p) (drop U) := by
  intro j
  rw [drop_coeff,mul_assoc,← pow_succ']
  exact H _

omit [CharP k p] [Infinite k] in
lemma Box.teich (H : Box p n P) : Small n (teichmuller p P) := by
  intro j
  cases j with
  | zero =>
    rw [pow_zero,mul_one,teichmuller_coeff_zero]
    exact H
  | succ j =>
    rw [teichmuller_coeff_pos _ _ _ (Nat.succ_pos _)]
    exact Box.zero _ _

omit [Fact p.Prime] [CharP k p] [Infinite k] in
lemma Small.mono {m : ℕ} (H : Small n U) (hm : n ≤ m) : Small m U :=
  fun j => (H j).mono (Nat.mul_le_mul_right _ hm)

end ABCHeight.WittArc.Pent
