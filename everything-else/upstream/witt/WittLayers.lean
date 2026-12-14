import WittArcDiff
import WittArcCore
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Weighted layers and the two charts

Write a principal unit as `1 + V(Z)` with V the Verschiebung.
The product law on tails is `Z + Z' + p Z Z'`. This file converts the two
degree bounds on an inverse pair into one bound in each reciprocal chart.
-/

noncomputable section

open Finset MvPolynomial
namespace ABCHeight.WittArc

variable {k : Type*} [Field k]

def selectTerms (P : MP k) (s : Finset Exp) : MP k :=
  ∑ e ∈ s, monomial e (P.coeff e)

theorem coeff_selectTerms (P : MP k) (s : Finset Exp) (d : Exp) :
    (selectTerms P s).coeff d = if d ∈ s then P.coeff d else 0 := by
  classical
  rw [selectTerms, coeff_sum]
  simp_rw [coeff_monomial]
  simp

theorem mem_selectTerms (P : MP k) (s : Finset Exp) (d : Exp) :
    d ∈ (selectTerms P s).support ↔ d ∈ s ∧ d ∈ P.support := by
  classical
  rw [mem_support_iff, mem_support_iff, coeff_selectTerms]
  split <;> simp_all

def weights (p : ℕ) (Q : MP k) : Finset ℕ := Q.support.image (wt p)

def layer (p : ℕ) (Q : MP k) (i : ℕ) : MP k :=
  selectTerms Q (Q.support.filter fun d => wt p d = i)

theorem mem_layer (p : ℕ) (Q : MP k) (i : ℕ) (d : Exp) :
    d ∈ (layer p Q i).support ↔ d ∈ Q.support ∧ wt p d = i := by
  rw [layer, mem_selectTerms, mem_filter]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩

theorem sum_layers (p : ℕ) (Q : MP k) :
    ∑ i ∈ weights p Q, layer p Q i = Q := by
  have hm : ∀ d ∈ Q.support, wt p d ∈ weights p Q :=
    fun d hd => mem_image_of_mem _ hd
  calc
    _ = selectTerms Q Q.support :=
      sum_fiberwise_of_maps_to hm (fun d => monomial d (Q.coeff d))
    _ = Q := by
      ext d
      rw [coeff_selectTerms]
      split
      · rfl
      · symm; exact not_ne_iff.mp (by simpa only [mem_support_iff] using ‹d ∉ Q.support›)

def trim (h : ℕ) (P : MP k) : MP k := by
  classical
  exact selectTerms P (P.support.filter (Fits h))

theorem mem_trim (h : ℕ) (P : MP k) {d : Exp} (hd : d ∈ (trim h P).support) :
    Fits h d := by
  classical
  exact (mem_filter.mp ((mem_selectTerms _ _ _).mp hd).1).2

theorem eval_trim (h : ℕ) (P : MP k) (v : ℕ → k) :
    eval v (trim h P) = eval (fun j => if j < h then v j else 0) P := by
  classical
  unfold trim selectTerms
  rw [map_sum, eval_eq, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [eval_monomial, Finsupp.prod]
  split
  next hf =>
    congr 1
    exact prod_congr rfl fun j hj => by simp [hf j hj]
  next hf =>
    unfold Fits at hf
    push Not at hf
    obtain ⟨j, hj, hj'⟩ := hf
    rw [prod_eq_zero hj, mul_zero]
    rw [ite_eq_right (not_lt.mpr hj'), zero_pow (Finsupp.mem_support_iff.mp hj)]

theorem eval_same {h : ℕ} {P : MP k} (hP : ∀ d ∈ P.support, Fits h d)
    {v w : ℕ → k} (he : ∀ j < h, v j = w j) : eval v P = eval w P := by
  rw [eval_eq, eval_eq]
  refine sum_congr rfl fun d hd => congrArg (P.coeff d * ·) ?_
  exact prod_congr rfl fun j hj => by rw [he j (hP d hd j hj)]

theorem eval_dilate (p : ℕ) {i : ℕ} {P : MP k} (hw : ∀ d ∈ P.support, wt p d = i)
    (x : k) (v : ℕ → k) :
    eval (fun j => x^(p^j) * v j) P = x^i * eval v P := by
  rw [eval_eq, eval_eq, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, ← pow_mul]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← hw d hd, wt, Finsupp.sum]
  exact mul_left_comm _ _ _

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem layer_scale (Q : MP k) (i : ℕ) (x : k) (W : WittVector p k) :
    eval (WittVector.teichmuller p x * W).coeff (layer p Q i) =
      x^i * eval W.coeff (layer p Q i) := by
  rw [show (WittVector.teichmuller p x * W).coeff = (fun j => x^(p^j) * W.coeff j) from
    funext (scale_coeff x W)]
  exact eval_dilate p (fun d hd => ((mem_layer _ _ _ _).mp hd).2) _ _

theorem expand_scale (Q : MP k) (x : k) (W : WittVector p k) :
    eval (WittVector.teichmuller p x * W).coeff Q =
      ∑ i ∈ weights p Q, x^i * eval W.coeff (layer p Q i) := by
  conv_lhs => rw [← sum_layers p Q, map_sum]
  exact sum_congr rfl fun i _ => layer_scale Q i x W

theorem weights_le {p' b : ℕ} {Q : MP k} (hQ : ∀ d ∈ Q.support, wt p' d ≤ b) :
    ∀ i ∈ weights p' Q, i ≤ b := by
  intro i hi
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hi
  exact hQ d hd

theorem scale_degree (R : MP k) {m : ℕ} (hm : ∀ d ∈ R.support, wt p d ≤ m)
    (W : WittVector p k) :
    ∃ P : Polynomial k, P.natDegree ≤ m ∧
      ∀ x : k, P.eval x = eval (WittVector.teichmuller p x * W).coeff R := by
  refine ⟨∑ i ∈ weights p R, Polynomial.C (eval W.coeff (layer p R i)) *
    Polynomial.X^i, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; exact weights_le hm i hi)
  · intro x
    rw [Polynomial.eval_finsetSum, expand_scale]
    exact sum_congr rfl fun i _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]

def chart (p : ℕ) [Fact p.Prime] [CharP k p] (h : ℕ) (Q : MP k) (i : ℕ) : MP k :=
  trim h (eval₂Hom C (B (WittVector.mk p X : WittVector p (MP k))).coeff (layer p Q i))

theorem chart_fits (h : ℕ) (Q : MP k) (i : ℕ) (d : Exp)
    (hd : d ∈ (chart p h Q i).support) : Fits h d := mem_trim _ _ hd

theorem eval_comp {v : ℕ → k} (g : ℕ → MP k) (P : MP k) :
    eval v (eval₂Hom C g P) = eval (fun j => eval v (g j)) P := by
  change eval v (eval₂ C g P) = _
  rw [eval_eval₂]
  have hid : (eval v).comp C = RingHom.id k := RingHom.ext fun x => eval_C (f := v) x
  rw [hid]
  rfl

theorem eval_B (v : ℕ → k) (j : ℕ) :
    eval v ((B (WittVector.mk p X : WittVector p (MP k))).coeff j) =
      (B (WittVector.mk p v)).coeff j := by
  rw [← WittVector.map_coeff, B_map]
  have hv : WittVector.map (eval v) (WittVector.mk p X) = WittVector.mk p v := by
    ext i
    exact eval_X (f := v) i
  rw [hv]

theorem chart_eval {h : ℕ} {Q : MP k} (hQ : ∀ d ∈ Q.support, Fits (h+1) d)
    (i : ℕ) (W : WittVector p k) :
    eval W.coeff (chart p h Q i) = eval (B W).coeff (layer p Q i) := by
  rw [chart, eval_trim, eval_comp]
  let v := fun j => if j < h then W.coeff j else 0
  have hw : ∀ j < h, (WittVector.mk p v).coeff j = W.coeff j :=
    fun j hj => show v j = _ by simp [v, hj]
  apply eval_same (h := h+1) (fun d hd => hQ d ((mem_layer _ _ _ _).mp hd).1)
  intro j hj
  rw [eval_B]
  cases j with
  | zero => rw [B_zero, B_zero]
  | succ j =>
    have hjh : j < h := by omega
    apply sub_eq_zero.mp
    rw [B_coeff_diff _ _ _ (fun r hr => hw r (hr.trans hjh)), hw j hjh, sub_self]

/-- Equality of the two presentations on all pairs of inverse principal units. -/
def OnInverse (p : ℕ) [Fact p.Prime] (Q R : MP k) : Prop :=
  ∀ Z T : WittVector p k, Z + T + (p : WittVector p k) * Z * T = 0 →
    eval Z.coeff Q = eval T.coeff R

theorem chart_opposite {h m : ℕ} {Q R : MP k} (hQ : ∀ d ∈ Q.support, Fits (h+1) d)
    (hm : ∀ d ∈ R.support, wt p d ≤ m) (he : OnInverse p Q R) :
    Opposite p (weights p Q) (chart p h Q) m := by
  intro W
  obtain ⟨P, hd, hp⟩ := scale_degree R hm (-(B W))
  refine ⟨P, hd, fun x => ?_⟩
  rw [hp, mul_neg, ← he _ _ (reciprocal x W), expand_scale]
  exact sum_congr rfl fun i _ => by rw [chart_eval hQ]

end ABCHeight.WittArc
