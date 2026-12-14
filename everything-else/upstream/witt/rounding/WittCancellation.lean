import WittLowerSlots

/-! # A leading-term cancellation supplies a counterexample -/

noncomputable section
namespace ABCHeight.WittArc

open Finset MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

def slotDifference (h : ℕ) (e : Exp) : MP k := X h - monomial e 1

omit [CharP k p] in
lemma slotDifference_mem {h : ℕ} {e : Exp} (hfit : Fits h e) :
    Finsupp.single h 1 ∈ (slotDifference h e : MP k).support := by
  have he : e ≠ Finsupp.single h 1 := by
    rintro rfl
    have := hfit h (by rw [Finsupp.mem_support_iff,Finsupp.single_eq_same]; exact one_ne_zero)
    omega
  rw [mem_support_iff,slotDifference,coeff_sub,coeff_X_same,coeff_monomial]
  simp [he]

omit [CharP k p] in
lemma slotDifference_cases {h : ℕ} {e d : Exp}
    (hd : d ∈ (slotDifference h e : MP k).support) :
    d = Finsupp.single h 1 ∨ d = e := by
  by_contra! hne
  rw [mem_support_iff,slotDifference,coeff_sub,coeff_X,coeff_monomial] at hd
  simp [hne.1.symm,hne.2.symm] at hd

omit [CharP k p] in
lemma slotDifference_fits {h : ℕ} {e d : Exp} (hfit : Fits h e)
    (hd : d ∈ (slotDifference h e : MP k).support) :
    Fits (h+1) d := by
  intro j hj
  rcases slotDifference_cases hd with rfl|rfl
  · have := mem_singleton.mp (Finsupp.support_single_subset hj)
    omega
  · exact lt_trans (hfit j hj) (Nat.lt_succ_self h)

lemma LowerSlots.presents {h : ℕ} {e : Exp} {R : MP k}
    (H : LowerSlots p h ((h+1)*p^h) e R) :
    Presents p (slotDifference h e) (inverseTerm p h 1-R) := by
  intro U V hu hv huv
  have hX := inverseTerm_presents h 1 U V hu hv huv
  rw [pow_one] at hX
  rw [slotDifference,map_sub,map_sub,hX,H.pair U V hu hv huv]

lemma LowerSlots.bound [Infinite k] {h : ℕ} {e : Exp} {R : MP k}
    (H : LowerSlots p h ((h+1)*p^h) e R) :
    ∀ d ∈ (inverseTerm p h 1-R).support, wt p d ≤ (h+1)*p^h-1 := by
  have hp := (Fact.out : p.Prime).pos
  have hX := inverseTerm_reverses (p := p) (k := k) h 1
  rw [mul_one] at hX
  exact hX.cancel H.val (by positivity)

/-- The asserted simultaneous rounding is contradicted by a pair of polynomials. -/
def FailsAt (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] (h j : ℕ) : Prop :=
  ∃ (Q R : MP k) (d : Exp) (n m : ℕ),
      (∀ e ∈ Q.support, Fits (h+1) e) ∧
      (∀ e ∈ Q.support, wt p e ≤ n) ∧
      (∀ e ∈ R.support, wt p e ≤ m) ∧
      Presents p Q R ∧ OnInverse p Q R ∧ d ∈ Q.support ∧ d h = 1 ∧ d 0 = 0 ∧
      n/p^j+m/p^j < (h+2)*p^(h-j)*d h

variable [Infinite k] {h j : ℕ}

lemma LowerSlots.fails_at {e : Exp} {R : MP k}
    (H : LowerSlots p h ((h+1)*p^h) e R) (hh : 2 ≤ h)
    (hj : j ≤ h) (hcost : wt p e < p^h+p^j) : FailsAt k p h j := by
  have hp := (Fact.out : p.Prime).pos
  have hslot : ∀ d ∈ (slotDifference h e : MP k).support, wt p d ≤ p^h+p^j-1 := by
    intro d hd
    rcases slotDifference_cases hd with rfl|rfl
    · have hp' := pow_pos hp j
      rw [slot_weight,mul_one]
      omega
    · omega
  refine ⟨slotDifference h e,inverseTerm p h 1-R,Finsupp.single h 1,
    p^h+p^j-1,(h+1)*p^h-1,fun _ hd => slotDifference_fits H.fits hd,
    hslot,H.bound,H.presents,H.presents.onInverse,
    slotDifference_mem H.fits,Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by omega),?_⟩
  have hpj := pow_pos hp j
  have hph := pow_pos hp h
  have hm : p^(h-j)*p^j = p^h := by rw [← pow_add,Nat.sub_add_cancel hj]
  have h1 : (p^h+p^j-1)/p^j < p^(h-j)+1 := by
    rw [Nat.div_lt_iff_lt_mul hpj,add_mul,one_mul,hm]
    omega
  have h2 : ((h+1)*p^h-1)/p^j < (h+1)*p^(h-j) := by
    rw [Nat.div_lt_iff_lt_mul hpj,mul_assoc,hm]
    exact Nat.sub_lt (Nat.mul_pos (Nat.succ_pos h) hph) one_pos
  rw [Finsupp.single_eq_same,mul_one,show h+2=(h+1)+1 from rfl,add_mul (h+1) 1,one_mul]
  omega

end ABCHeight.WittArc
