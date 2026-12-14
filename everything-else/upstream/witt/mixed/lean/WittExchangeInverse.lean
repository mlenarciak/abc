import WittFineSharp

/-! # Inversion preserves the largest tuple of any polynomial -/

noncomputable section
namespace ABCHeight.InverseWitt.Mixed.Exchange

open Finset MvPolynomial TopTerm
variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {j h m : ℕ} {a : Exp} {Q R : MP k}

omit [CharP k p] in
lemma move_swap (D Z : WittVector p k) : move D Z = move Z D := by
  unfold move
  ring

lemma inverse_diff {T U Z W : WittVector p k} (ht : move T Z = 0) (hu : move U W = 0)
    (hj : ∀ i < j, T.coeff i = U.coeff i) :
    Z.coeff j - W.coeff j = U.coeff j - T.coeff j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hl : ∀ i < j, Z.coeff i = W.coeff i := by
      intro i hi
      have hh := ih i hi (fun s hs => hj _ (hs.trans hi))
      exact sub_eq_zero.mp (by rw [hh,hj i hi,sub_self])
    have h1 := move_diff Z U T j (fun i hi => (hj i hi).symm)
    have h2 := move_diff U Z W j hl
    rw [move_swap Z U,move_swap Z T,ht] at h1
    rw [hu] at h2
    exact h2.symm.trans h1

def substitute (p : ℕ) [Fact p.Prime] : MP k →+* MP k :=
  eval₂Hom C (fun j => inverseTerm p j 1)

lemma inv_value {T Z : WittVector p k} (ht : move T Z = 0) (j : ℕ) :
    eval T.coeff (inverseTerm p j 1) = Z.coeff j := by
  have he := (inverseTerm_presents j 1).onInverse Z T ht
  rw [pow_one,eval_X] at he
  exact he.symm

variable [Infinite k]

lemma inv_var (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) :
    (inverseTerm p j 1 : MP k) = trim j (inverseTerm p j 1) - X j := by
  apply MvPolynomial.funext
  intro v
  let T := WittVector.mk p v
  let U := WittVector.mk p fun t => if t < j then v t else 0
  obtain ⟨Z,ht⟩ := inverse_move T
  obtain ⟨W,hu⟩ := inverse_move U
  rw [map_sub,eval_trim,eval_X]
  change eval T.coeff _ = eval U.coeff _ - T.coeff j
  rw [inv_value ht,inv_value hu]
  have hv := inverse_diff ht hu (j:=j) (fun i hi => (ite_eq_left hi).symm)
  rw [show U.coeff j = 0 from ite_eq_right (lt_irrefl _),zero_sub] at hv
  rw [sub_eq_iff_eq_add.mp hv,add_comm,sub_eq_add_neg]

lemma inv_bound (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) :
    Bound (Finsupp.single j 1) (substitute p (X j : MP k)) := by
  rw [substitute,eval₂Hom_X',inv_var]
  exact (Bound.lower j fun _ he => mem_trim _ _ he).sub (Bound.var j)

lemma inverse_eq (he : OnInverse p Q R) : R = substitute p Q := by
  apply MvPolynomial.funext
  intro v
  let T := WittVector.mk p v
  obtain ⟨Z,ht⟩ := inverse_move T
  change eval T.coeff _ = eval T.coeff _
  rw [← he Z T ht,substitute,eval_comp]
  simp_rw [inv_value ht]

lemma inverse_bound (he : OnInverse p Q R) (B : Bound a Q)
    (hf : ∀ e ∈ Q.support, Fits h e) : Bound a R := by
  rw [inverse_eq he]
  exact B.substitute hf _ (eval₂Hom_C _ _) (fun i _ => inv_bound p i)

lemma leading_preserved (he : OnInverse p Q R)
    (hQ : ∀ e ∈ Q.support, Fits h e) (hR : ∀ e ∈ R.support, Fits h e)
    (B : Bound a Q) (ha : a ∈ Q.support) : a ∈ R.support := by
  have hne : R.support.Nonempty := by
    by_contra ht
    have hr : R=0 := MvPolynomial.support_eq_empty.mp (not_nonempty_iff_eq_empty.mp ht)
    have hh : OnInverse p R Q := fun T Z h => (he Z T ((move_swap T Z).trans h)).symm
    rw [inverse_eq hh,hr,map_zero,support_zero] at ha
    exact notMem_empty _ ha
  obtain ⟨b,hb,hb'⟩ := R.support.exists_max_image (fun x => toColex x) hne
  have hh : OnInverse p R Q := fun T Z h => (he Z T ((move_swap T Z).trans h)).symm
  have hle := inverse_bound hh (a:=b) hb' hR a ha
  have hge := inverse_bound he B hQ b hb
  rw [toColex.injective (le_antisymm hle hge)]
  exact hb

end ABCHeight.InverseWitt.Mixed.Exchange
