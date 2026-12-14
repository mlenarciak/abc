import WittFlagReverse

/-! # Tracking the ordinary and opposite degree of a lower-coordinate monomial -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

structure LowerSlots (p : ℕ) [Fact p.Prime] (h W : ℕ) (e : Exp) (R : MP k) : Prop where
  fits : Fits h e
  pair : Presents p (monomial e 1) R
  val : Reverses p W R

lemma lower_one (W : ℕ) :
    LowerSlots p 1 W (Finsupp.single 0 W) (inverseTerm p 0 W : MP k) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have := mem_singleton.mp (Finsupp.support_single_subset hj)
    omega
  · rw [← X_pow_eq_monomial]
    exact inverseTerm_presents _ _
  · simpa only [zero_add,pow_zero,one_mul] using
      (inverseTerm_reverses (p := p) (k := k) 0 W)

lemma LowerSlots.extend {h W : ℕ} {e : Exp} {R : MP k}
    (H : LowerSlots p h W e R) (a : ℕ) :
    LowerSlots p (h+1) (W + (h+1)*p^h*a) (e+Finsupp.single h a)
      (R * inverseTerm p h a) := by
  refine ⟨?_,?_,H.val.mul (inverseTerm_reverses h a)⟩
  · intro j hj
    rw [Finsupp.support_add_eq_union,mem_union] at hj
    rcases hj with hj|hj
    · exact lt_trans (H.fits _ hj) (Nat.lt_succ_self h)
    · have := mem_singleton.mp (Finsupp.support_single_subset hj)
      omega
  · have he : (monomial (e+Finsupp.single h a) 1 : MP k) = monomial e 1 * X h^a := by
      rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul]
    rw [he]
    intro U V hu hv huv
    rw [map_mul,map_mul,H.pair U V hu hv huv,
      inverseTerm_presents h a U V hu hv huv]

lemma slot_weight (p h a : ℕ) : wt p (Finsupp.single h a) = p^h*a := by
  rw [wt,Finsupp.sum_single_index (by simp)]

end ABCHeight.WittArc
