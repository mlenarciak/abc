import WittStretchPath
import WittReversal

/-! # The initial layer of a translated polynomial -/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {h a m : ℕ} {P Q : MP k}

def stretchSeries (m : ℕ) (P : MP k) (W A : WittVector p k) : Polynomial k :=
  ∑ i ∈ weights p P, X^(m-i) * translatePath (layer p P i) W A

lemma stretchSeries_eval (hw : ∀ i ∈ weights p P, i ≤ m) (W A : WittVector p k)
    (t : k) (ht : t ≠ 0) :
    (stretchSeries m P W A).eval t =
      t^m * MvPolynomial.eval (teichmuller p t⁻¹ * W + A).coeff P := by
  have he : teichmuller p t⁻¹ * W + A =
      teichmuller p t⁻¹ * (W + teichmuller p t * A) := by
    rw [mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  rw [stretchSeries,eval_finsetSum,he,expand_scale,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_mul,eval_pow,eval_X,translatePath_eval,inv_pow,← mul_assoc,
    ← pow_sub₀ _ ht (hw i hi)]

omit [CharP k p] in
lemma stretchSeries_zero (hw : ∀ i ∈ weights p P, i ≤ m) (W A : WittVector p k) :
    (stretchSeries m P W A).eval 0 =
      MvPolynomial.eval W.coeff (layer p P m) := by
  rw [stretchSeries,eval_finsetSum,sum_eq_single m]
  · rw [Nat.sub_self,pow_zero,one_mul,translatePath_eval,teichmuller_zero,zero_mul,add_zero]
  · intro j hj hne
    rw [eval_mul,eval_pow,eval_X,zero_pow (Nat.sub_pos_of_lt
      (lt_of_le_of_ne (hw j hj) hne)).ne',zero_mul]
  · intro hm
    simp [layer_none p _ _ hm,translatePath]

variable [Infinite k]

lemma affine_layer (hw : ∀ i ∈ weights p P, i ≤ m) (D A : WittVector p k)
    (hQ : ∀ W : WittVector p k, MvPolynomial.eval W.coeff Q =
        MvPolynomial.eval (W * D + A).coeff P) :
    (∀ e ∈ Q.support, wt p e ≤ m) ∧
    ∀ W : WittVector p k, MvPolynomial.eval W.coeff (layer p Q m) =
        MvPolynomial.eval (W * D).coeff (layer p P m) := by
  have he (v : ℕ → k) (t : k) (ht : t ≠ 0) :
      (stretchSeries m P (WittVector.mk p v * D) A).eval t =
      t^m * MvPolynomial.eval (fun j => t⁻¹^(p^j)*v j) Q := by
    have hz : (fun j => t⁻¹^(p^j)*v j) = (teichmuller p t⁻¹ * WittVector.mk p v).coeff :=
      funext fun j => (scale_coeff _ _ _).symm
    rw [hz,hQ,stretchSeries_eval hw _ _ _ ht,mul_assoc]
  have hdeg : ∀ e ∈ Q.support, wt p e ≤ m :=
    degree_by_reversal fun v => ⟨_,he v⟩
  refine ⟨hdeg,?_⟩
  intro W
  have hp : stretchSeries m Q W 0 = stretchSeries m P (W*D) A := by
    apply eq_on_chart (a := 1) (g := 1) eval_one eval_one
    intro t ht _ _
    rw [stretchSeries_eval (weights_le hdeg) _ _ _ ht,add_zero,hQ,
      stretchSeries_eval hw _ _ _ ht,mul_assoc]
  rw [← stretchSeries_zero (weights_le hdeg) W 0,hp,stretchSeries_zero hw]

lemma stretch_chart (hQ : ∀ e ∈ Q.support, Fits (h+1) e) (a : ℕ)
    (W A : WittVector p k) :
    MvPolynomial.eval W.coeff (chart p h (stretch h Q A) a) =
      MvPolynomial.eval (W * multiplier A + A).coeff (chart p h Q a) := by
  have he : scalarSeries p (stretch h Q A) (B W).coeff =
      scalarSeries p Q (B (W * multiplier A + A)).coeff := by
    apply Polynomial.funext
    intro t
    rw [scalarSeries_eval,scalarSeries_eval,stretch_eval hQ,mul_assoc,B_affine]
  rw [chart_eval (Q := stretch h Q A) (fun _ he' => mem_trim (h+1) _ he'),
    chart_eval hQ,← scalarSeries_coeff,he,scalarSeries_coeff]

lemma stretch_initial (hQ : ∀ e ∈ Q.support, Fits (h+1) e) {d : Exp}
    (hd : ∀ e ∈ (chart p h Q a).support, Index p a e ≤ Index p a d)
    (A : WittVector p k) :
    (∀ e ∈ (chart p h (stretch h Q A) a).support, Index p a e ≤ Index p a d) ∧
    ∀ W : WittVector p k, MvPolynomial.eval W.coeff
      (initial p (Index p a d) a (chart p h (stretch h Q A) a)) =
    MvPolynomial.eval (W*multiplier A).coeff
      (initial p (Index p a d) a (chart p h Q a)) := by
  have hw : ∀ i ∈ weights p (chart p h Q a), i ≤ wt p d := by
    apply weights_le
    intro e he
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left (hd e he))
      (Fact.out : p.Prime).pos
  obtain ⟨hl,hh⟩ := affine_layer hw (multiplier A) A (fun W => stretch_chart hQ a W A)
  refine ⟨fun e he => Nat.add_le_add_left (Nat.mul_le_mul_left _ (hl e he)) _,?_⟩
  intro W
  rw [initial_layer (show Index p a d = a+p*wt p d from rfl),initial_layer
    (show Index p a d = a+p*wt p d from rfl),hh]

end ABCHeight.WittArc
