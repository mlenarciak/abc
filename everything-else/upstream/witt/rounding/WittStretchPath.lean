import WittStretchAction
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Evaluation on an affine path in Witt coordinates -/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector Polynomial

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

def scalarSeries (p : ℕ) (Q : MP k) (v : ℕ → k) : Polynomial k :=
  ∑ i ∈ weights p Q, C (MvPolynomial.eval v (layer p Q i)) * X^i

lemma scalarSeries_eval (Q : MP k) (Z : WittVector p k) (t : k) :
    (scalarSeries p Q Z.coeff).eval t =
      MvPolynomial.eval (teichmuller p t * Z).coeff Q := by
  rw [scalarSeries,eval_finsetSum,expand_scale]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

lemma layer_none (p i : ℕ) (Q : MP k) (hi : i ∉ weights p Q) :
    layer p Q i = 0 := by
  apply MvPolynomial.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨hd,hwt⟩ := (mem_layer p Q i d).mp hd
  exact hi (mem_image.mpr ⟨d,hd,hwt⟩)

lemma weightedSeries_coeff (p i : ℕ) (Q : MP k) (g : MP k → k) (hg : g 0 = 0) :
    (∑ j ∈ weights p Q, C (g (layer p Q j))*X^j).coeff i = g (layer p Q i) := by
  rw [finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
  · intro hi
    rw [coeff_C_mul_X_pow,ite_eq_left rfl,layer_none p i Q hi,hg]

lemma scalarSeries_coeff (p i : ℕ) (Q : MP k) (v : ℕ → k) :
    (scalarSeries p Q v).coeff i = MvPolynomial.eval v (layer p Q i) :=
  weightedSeries_coeff _ _ _ _ (map_zero _)

def translatePath (P : MP k) (W A : WittVector p k) : Polynomial k :=
  MvPolynomial.eval₂Hom C
    (WittVector.map C W + teichmuller p X * WittVector.map C A).coeff P

omit [CharP k p] in
lemma translatePath_eval (P : MP k) (W A : WittVector p k) (v : k) :
    (translatePath P W A).eval v =
      MvPolynomial.eval (W + teichmuller p v * A).coeff P := by
  have hc : (evalRingHom v).comp C = RingHom.id k := RingHom.ext fun t => eval_C
  have hw (Z : WittVector p k) : WittVector.map (evalRingHom v) (WittVector.map C Z) = Z := by
    ext1 j
    exact eval_C
  rw [← coe_evalRingHom,translatePath]
  rw [MvPolynomial.map_eval₂Hom,hc]
  simp_rw [← WittVector.map_coeff,map_add,map_mul,map_teichmuller,hw]
  rw [show evalRingHom v X = v from eval_X]
  rfl

omit [CharP k p] in
lemma initial_layer {D a j : ℕ} (hD : D = a+p*j) (P : MP k) :
    initial p D a P = layer p P j := by
  have hp := (Fact.out : p.Prime).pos
  unfold initial layer
  congr 1
  apply Finset.filter_congr
  intro e _
  rw [Index,hD,Nat.add_right_inj,Nat.mul_right_inj hp.ne']

end ABCHeight.WittArc
