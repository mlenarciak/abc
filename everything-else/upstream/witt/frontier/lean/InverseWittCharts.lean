import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.TeichmullerSeries
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

section
/-! # The reciprocal chart for Witt vectors -/

namespace ABCHeight.InverseWitt

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k l : Type*} [CommRing k] [CommRing l]

/-- Delete the first coordinate, without any Frobenius twist. -/
def drop (W : WittVector p k) : WittVector p k :=
  WittVector.mk p (fun j => W.coeff (j + 1))

omit hp [CommRing k] in
theorem drop_coeff (W : WittVector p k) (j : ℕ) :
    (drop W).coeff j = W.coeff (j + 1) := rfl

theorem drop_map (f : k →+* l) (W : WittVector p k) :
    WittVector.map f (drop W) = drop (WittVector.map f W) := rfl

theorem teich_add_V (x : k) (W : WittVector p k) (j : ℕ) :
    (teichmuller p x + verschiebung W).coeff (j+1) = W.coeff j := by
  have hd : ∀ i, (teichmuller p x).coeff i = 0 ∨ (verschiebung W).coeff i = 0 := by
    rintro (_|i)
    · exact .inr rfl
    · exact .inl rfl
  rw [coeff_add_of_disjoint (j+1) _ _ hd, teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
    zero_add]
  rfl

theorem split_W (W : WittVector p k) :
    teichmuller p (W.coeff 0) + verschiebung (drop W) = W := by
  ext j
  cases j with
  | zero => rw [add_coeff_zero, teichmuller_coeff_zero, verschiebung_coeff_zero, add_zero]
  | succ j => exact teich_add_V _ _ _

theorem V_drop (W : WittVector p k) (h : W.coeff 0 = 0) :
    verschiebung (drop W) = W := by
  simpa only [h, teichmuller_zero, zero_add] using split_W W

variable [CharP k p] [CharP l p]

theorem F_teich (x : k) :
    WittVector.frobenius (teichmuller p x) = teichmuller p (x ^ p) := by
  rw [WittVector.frobenius_eq_map_frobenius, map_teichmuller, _root_.frobenius_def]

theorem teich_mul_V (x : k) (W : WittVector p k) :
    teichmuller p x * verschiebung W = verschiebung (teichmuller p (x^p) * W) := by
  rw [mul_comm, ← verschiebung_mul_frobenius, F_teich, mul_comm]

theorem scale_coeff (x : k) (Z : WittVector p k) (j : ℕ) :
    (teichmuller p x * Z).coeff j = x^(p^j) * Z.coeff j := by
  induction j generalizing x Z with
  | zero => rw [mul_coeff_zero, teichmuller_coeff_zero, pow_zero, pow_one]
  | succ j ih =>
    have eq : teichmuller p x * Z =
        teichmuller p (x * Z.coeff 0) + verschiebung (teichmuller p (x^p) * drop Z) := by
      rw [map_mul, ← teich_mul_V, ← mul_add, split_W]
    rw [eq, teich_add_V, ih, drop_coeff, ← pow_mul, pow_succ']

private def BUnit (W : WittVector p k) : (WittVector p k)ˣ :=
  WittVector.mkUnit (a := 1) (A := 1 - verschiebung W) (by
    change constantCoeff (1 - verschiebung W) = _
    rw [map_sub]
    change (1 : WittVector p k).coeff 0 - (verschiebung W).coeff 0 = _
    rw [one_coeff_zero, verschiebung_coeff_zero, sub_zero]
    rfl)

/-- The reciprocal of the principal unit with negative tail W. -/
def B (W : WittVector p k) : WittVector p k := ↑(BUnit W)⁻¹

theorem mul_B (W : WittVector p k) : (1 - verschiebung W) * B W = 1 := by
  exact Units.mul_inv (BUnit W)

theorem B_mul (W : WittVector p k) : B W * (1 - verschiebung W) = 1 := by
  rw [mul_comm, mul_B]

theorem B_unique (W A : WittVector p k) (h : A * (1 - verschiebung W) = 1) :
    A = B W := by
  calc A = A * ((1 - verschiebung W) * B W) := by rw [mul_B, mul_one]
       _ = B W := by rw [← mul_assoc, h, one_mul]

theorem B_map (f : k →+* l) (W : WittVector p k) :
    WittVector.map f (B W) = B (WittVector.map f W) := by
  apply B_unique
  simpa only [map_mul, map_one, map_sub, map_verschiebung] using
    congrArg (WittVector.map f) (B_mul W)

theorem B_zero (W : WittVector p k) : (B W).coeff 0 = 1 := by
  have h := congrArg (constantCoeff : WittVector p k →+* k) (B_mul W)
  rw [map_mul, map_sub, map_one] at h
  change (B W).coeff 0 * (1 - (verschiebung W).coeff 0) = 1 at h
  simpa only [verschiebung_coeff_zero, sub_zero, mul_one] using h

theorem reciprocal (x : k) (W : WittVector p k) :
    let Z := teichmuller p x * B (W + teichmuller p (x^p))
    let Z' := -(teichmuller p x * B W)
    Z + Z' + (p : WittVector p k) * Z * Z' = 0 := by
  have h := B_mul (W + teichmuller p (x^p))
  rw [map_add, ← F_teich, verschiebung_frobenius, F_teich] at h
  dsimp only
  linear_combination
    teichmuller p x * B W * h -
    teichmuller p x * B (W + teichmuller p (x^p)) * (B_mul W)

end ABCHeight.InverseWitt
end

section
/-! # Triangular differences in the Witt charts -/

namespace ABCHeight.InverseWitt

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k]

/-- At the first possibly different coordinate, Witt subtraction is ordinary subtraction. -/
theorem sub_coeff_eq (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    (W - Z).coeff j = W.coeff j - Z.coeff j := by
  induction j generalizing W Z with
  | zero => exact map_sub (constantCoeff : WittVector p k →+* k) W Z
  | succ j ih =>
    have hW : W - Z = verschiebung (drop W - drop Z) := by
      calc
        W - Z = (teichmuller p (W.coeff 0) + verschiebung (drop W)) -
            (teichmuller p (Z.coeff 0) + verschiebung (drop Z)) := by rw [split_W, split_W]
        _ = _ := by rw [h 0 (Nat.succ_pos _), add_sub_add_left_eq_sub, map_sub]
    rw [hW, verschiebung_coeff_succ, ih, drop_coeff, drop_coeff]
    exact fun i hi => h (i+1) (Nat.succ_lt_succ hi)

theorem sub_low_zero (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    ∀ i < j, (W - Z).coeff i = 0 := by
  intro i hi
  rw [sub_coeff_eq W Z i (fun r hr => h r (lt_trans hr hi)), h i hi, sub_self]

theorem low_eq_of_sub_zero (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, (W - Z).coeff i = 0) :
    ∀ i < j, W.coeff i = Z.coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    apply sub_eq_zero.mp
    rw [← sub_coeff_eq W Z i (fun r hr => ih r hr (lt_trans hr hi)), h i hi]

theorem add_coeff_diff (W Z A : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    (W + A).coeff j - (Z + A).coeff j = W.coeff j - Z.coeff j := by
  have he : ∀ i < j, (W + A).coeff i = (Z + A).coeff i := by
    apply low_eq_of_sub_zero
    rw [add_sub_add_right_eq_sub]
    exact sub_low_zero _ _ _ h
  rw [← sub_coeff_eq _ _ _ he, add_sub_add_right_eq_sub, sub_coeff_eq W Z j h]

variable [CharP k p]

theorem mul_lead_coeff (W A : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = 0) (hA : A.coeff 0 = 1) :
    (W * A).coeff j = W.coeff j := by
  induction j generalizing W A with
  | zero => rw [mul_coeff_zero, hA, mul_one]
  | succ j ih =>
    have he := V_drop W (h 0 (Nat.succ_pos _))
    calc
      (W * A).coeff (j+1) = (verschiebung (drop W) * A).coeff (j+1) := by rw [he]
      _ = (drop W * WittVector.frobenius A).coeff j := by
         rw [← verschiebung_mul_frobenius, verschiebung_coeff_add_one]
      _ = (drop W).coeff j := ih _ _ (fun i hi => h _ (Nat.succ_lt_succ hi)) (by
        rw [coeff_frobenius_charP, hA, one_pow])
      _ = _ := rfl

theorem B_sub (W Z : WittVector p k) :
    B W - B Z = verschiebung ((W - Z) * WittVector.frobenius (B W * B Z)) := by
  rw [verschiebung_mul_frobenius, map_sub]
  linear_combination B Z * (B_mul W) - B W * (B_mul Z)

theorem B_coeff_diff (W Z : WittVector p k) (j : ℕ)
    (h : ∀ i < j, W.coeff i = Z.coeff i) :
    (B W).coeff (j+1) - (B Z).coeff (j+1) = W.coeff j - Z.coeff j := by
  have hA : (WittVector.frobenius (B W * B Z)).coeff 0 = 1 := by
    rw [coeff_frobenius_charP, mul_coeff_zero, B_zero, B_zero, one_mul, one_pow]
  have hw := sub_low_zero W Z j h
  have he : ∀ i < j+1, (B W).coeff i = (B Z).coeff i := by
    apply low_eq_of_sub_zero
    rw [B_sub]
    rintro (_|i) hi
    · exact verschiebung_coeff_zero _
    · have h' := Nat.lt_of_succ_lt_succ hi
      rw [verschiebung_coeff_succ, mul_lead_coeff _ _ i (fun r hr =>
            hw r (lt_trans hr h')) hA, hw i h']
  rw [← sub_coeff_eq _ _ _ he, B_sub, verschiebung_coeff_add_one,
    mul_lead_coeff _ _ _ hw hA, sub_coeff_eq W Z j h]

end ABCHeight.InverseWitt
end

section
/-!
# Weighted support for polynomials on Witt vectors

Coordinate `j` is the ordinary Witt coordinate, indexed from zero.
Multiplying the Witt vector by the Teichmüller lift of a scalar scales
coordinate `j` by the scalar raised to `p ^ j`.
-/

namespace ABCHeight.InverseWitt

abbrev Exp := ℕ →₀ ℕ
abbrev MP (k : Type*) [CommSemiring k] := MvPolynomial ℕ k

def wt (p : ℕ) (d : Exp) : ℕ := d.sum fun j e => p ^ j * e

def tailWt (p : ℕ) (d : Exp) : ℕ := d.sum fun j e => if j = 0 then 0 else p ^ j * e

def Fits (h : ℕ) (d : Exp) : Prop := ∀ j ∈ d.support, j < h

def Index (p i : ℕ) (d : Exp) : ℕ := i + p * wt p d

def Active {k : Type*} [Field k] (I : Finset ℕ) (f : ℕ → MP k) (i : ℕ) (d : Exp) : Prop :=
  i ∈ I ∧ d ∈ (f i).support

def Leading {k : Type*} [Field k] (p N : ℕ) (I : Finset ℕ) (f : ℕ → MP k)
    (i : ℕ) (d : Exp) : Prop :=
  Active I f i d ∧
  ∀ r e, Active I f r e → Index p r e ≤ Index p i d ∧
    (Index p r e = Index p i d → tailWt N e ≤ tailWt N d ∧
      (tailWt N e = tailWt N d → (∀ j, 0 < j → e j = d j) ∧ i ≤ r))

def Opposite {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] (I : Finset ℕ)
    (f : ℕ → MP k) (m : ℕ) : Prop :=
  ∀ W : WittVector p k, ∃ P : Polynomial k, P.natDegree ≤ m ∧
    ∀ x : k, P.eval x = ∑ i ∈ I, x ^ i *
      MvPolynomial.eval (W + WittVector.teichmuller p (x ^ p)).coeff (f i)

end ABCHeight.InverseWitt
end

section
/-!
# Weighted layers and the two charts

Write a principal unit as `1 + V(Z)` with V the Verschiebung.
The product law on tails is `Z + Z' + p Z Z'`. This file converts the two
degree bounds on an inverse pair into one bound in each reciprocal chart.
-/

open Finset MvPolynomial
namespace ABCHeight.InverseWitt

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

end ABCHeight.InverseWitt
end

section
/-! # The polynomial Witt arc with two parameters -/

namespace ABCHeight.InverseWitt

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k l : Type*} [CommRing k] [CommRing l]

/-- A finite geometric series perturbed by a free Witt vector. -/
def L (h : ℕ) (t u : k) (R : WittVector p k) : WittVector p k :=
  (∑ j ∈ Finset.range (h+1), (p : WittVector p k)^j * teichmuller p (t^(h-j))) +
    teichmuller p u * R

theorem L_map (f : k →+* l) (h : ℕ) (t u : k) (R : WittVector p k) :
    WittVector.map f (L h t u R) = L h (f t) (f u) (WittVector.map f R) := by
  simp only [L, map_add, map_mul, map_sum, map_pow, map_natCast, map_teichmuller]

theorem L_zero (h : ℕ) (u : k) (R : WittVector p k) :
    L h 0 u R = (p : WittVector p k)^h + teichmuller p u * R := by
  unfold L
  rw [Finset.sum_eq_single h]
  · rw [Nat.sub_self, pow_zero, map_one, mul_one]
  · intro j hj ne
    rw [Finset.mem_range] at hj
    rw [zero_pow (show h-j ≠ 0 by omega), teichmuller_zero, mul_zero]
  · intro nh
    exact (nh (Finset.mem_range.mpr (Nat.lt_succ_self h))).elim

theorem L_telescoping (h : ℕ) (t : k) (R : WittVector p k) :
    L h t (t^(h+1)) R * (teichmuller p t - p) =
      teichmuller p (t^(h+1)) * (1 + (teichmuller p t - p) * R) - (p : WittVector p k)^(h+1) := by
  have he := geom_sum₂_mul (p : WittVector p k) (teichmuller p t) (h+1)
  simp only [Nat.add_sub_cancel] at he
  unfold L
  simp only [map_pow]
  linear_combination -he

variable [CharP k p]

theorem L_zero_coeff (h : ℕ) (u : k) (R : WittVector p k) (j : ℕ) (hj : j ≤ h) :
    (L h 0 u R).coeff j = (if j = h then 1 else 0) + u^(p^j) * R.coeff j := by
  have he : ∀ i < j, ((p : WittVector p k)^h).coeff i = (0 : WittVector p k).coeff i := by
    intro i hi
    rw [zero_coeff, coeff_p_pow_eq_zero _ _ (ne_of_lt (lt_of_lt_of_le hi hj))]
  have hh := add_coeff_diff _ _ (teichmuller p u * R) _ he
  rw [zero_add, scale_coeff, zero_coeff, sub_zero] at hh
  rw [L_zero, sub_eq_iff_eq_add.mp hh]
  split
  · subst j
    rw [coeff_p_pow]
  · rename_i hne
    rw [coeff_p_pow_eq_zero _ _ hne]

theorem L_zero_low (h : ℕ) (u : k) (R : WittVector p k) (j : ℕ) (hj : j < h) :
    (L h 0 u R).coeff j = u^(p^j) * R.coeff j := by
  rw [L_zero_coeff _ _ _ _ hj.le, ite_eq_right hj.ne, zero_add]

theorem L_zero_top (h : ℕ) (u : k) (R : WittVector p k) (hr : R.coeff h = 0) :
    (L h 0 u R).coeff h = 1 := by
  rw [L_zero_coeff _ _ _ _ (le_refl h), ite_eq_left rfl, hr, mul_zero, add_zero]

end ABCHeight.InverseWitt
end

section
/-!
# A two-variable coefficient comparison

Use an independent perturbation variable `u` first. On the curve
`u = t^s z`, the coefficient of `t^r` is polynomial in `z`. Its degree
is at most `r/s`, with the boundary term visible already at `t = 0`
before the substitution.
-/

open Finset Polynomial
namespace ABCHeight.InverseWitt

variable {k : Type*} [Field k]

def along (A : k[X][X]) (s : ℕ) (z : k) : k[X] :=
  A.eval (X^s * C z)

def rowPoly (A : k[X][X]) (s r : ℕ) : k[X] :=
  ∑ b ∈ A.support, C (if s*b ≤ r then (A.coeff b).coeff (r-s*b) else 0) * X^b

theorem row_eval (A : k[X][X]) (s r : ℕ) (z : k) :
    (rowPoly A s r).eval z = (along A s z).coeff r := by
  rw [rowPoly, eval_finsetSum, along, eval_eq_sum, sum_def, finsetSum_coeff]
  refine sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, ← map_pow,
    ← mul_assoc, coeff_mul_C, coeff_mul_X_pow']

theorem row_coeff (A : k[X][X]) (s r b : ℕ) :
    (rowPoly A s r).coeff b = if s*b ≤ r then (A.coeff b).coeff (r-s*b) else 0 := by
  rw [rowPoly, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hb : b ∈ A.support
  · rw [sum_eq_single_of_mem b hb]
    · simp
    · exact fun a _ ha => ite_eq_right (Ne.symm ha)
  · have hh : A.coeff b = 0 := by simpa [mem_support_iff] using hb
    rw [hh, coeff_zero, ite_self]
    exact sum_eq_zero fun a ha => ite_eq_right (by rintro rfl; exact hb ha)

theorem row_boundary (A : k[X][X]) (s b : ℕ) :
    (rowPoly A s (s*b)).coeff b = (A.map (evalRingHom 0)).coeff b := by
  rw [row_coeff, ite_eq_left (le_refl _), Nat.sub_self, coeff_map]
  exact (coeff_zero_eq_eval_zero _)

variable {p : ℕ} [Fact p.Prime]

def plane (h : ℕ) (P : MP k) (R : WittVector p k) : k[X][X] :=
  let cc : k →+* k[X][X] := C.comp C
  MvPolynomial.eval₂Hom cc (L h (C X) X (WittVector.map cc R)).coeff P

theorem plane_eval (h : ℕ) (P : MP k) (R : WittVector p k) (t u : k) :
    ((plane h P R).map (evalRingHom t)).eval u =
      MvPolynomial.eval (L h t u R).coeff P := by
  let cp := (C : k[X] →+* k[X][X]).comp C
  let φ : k[X][X] →+* k := eval₂RingHom (evalRingHom t) u
  have hc : φ.comp cp = RingHom.id k := by
    ext x
    change eval₂ (evalRingHom t) u (C (C x)) = x
    rw [eval₂_C]
    exact eval_C
  have hx : φ (X : k[X][X]) = u := eval₂_X _ _
  have ht : φ (C X) = t := by
    change eval₂ (evalRingHom t) u (C X) = t
    rw [eval₂_C]
    exact eval_X
  have hw : WittVector.map φ (WittVector.map cp R) = R := by
    ext j
    exact DFunLike.congr_fun hc (R.coeff j)
  rw [← eval₂_eq_eval_map]
  change φ (MvPolynomial.eval₂Hom cp (L h (C X) X (WittVector.map cp R)).coeff P) = _
  rw [MvPolynomial.map_eval₂Hom, hc]
  simp_rw [← WittVector.map_coeff, L_map, ht, hx, hw]
  rfl

theorem along_eval (h : ℕ) (P : MP k) (R : WittVector p k) (s : ℕ) (z t : k) :
    (along (plane h P R) s z).eval t =
      MvPolynomial.eval (L h t (t^s*z) R).coeff P := by
  rw [← plane_eval, along, ← eval₂_eq_eval_map]
  have hev : (evalRingHom t) (X^s * C z) = t^s*z := by
    change eval t _ = _
    rw [eval_mul, eval_C, eval_pow, eval_X]
  rw [← hev, eval₂_at_apply]
  rfl

end ABCHeight.InverseWitt
end

section
/-!
# Specialization after clearing a denominator

An identity `t^D G(t) F(t) = t^S P(t)` with `G(0) = 1` controls the low
coefficients of `F`. If `D > S` the relevant assertion is `P(0) = 0`.
-/

open Polynomial
namespace ABCHeight.InverseWitt

variable {k : Type*} [Field k]

def AtOrder (D S : ℕ) (F : k[X]) (c : k) : Prop :=
  (∀ r, r + D < S → F.coeff r = 0) ∧
  (if D ≤ S then F.coeff (S-D) else 0) = c

theorem atOrder_of_eq {D S : ℕ} {F G P : k[X]} (hg : G.eval 0 = 1)
    (he : X^D * (F * G) = X^S * P) :
    AtOrder D S F (P.eval 0) := by
  rcases le_or_gt D S with h | h
  · have he' : F * G = X^(S-D) * P := by
      apply mul_left_cancel₀ (pow_ne_zero D (X_ne_zero (R := k)))
      rw [← mul_assoc _ _ P, ← pow_add, Nat.add_sub_of_le h, he]
    have hc : IsCoprime X G := by
      have hd : X ∣ 1 - G := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_one, hg, sub_self]
      obtain ⟨Q, hq⟩ := hd
      exact ⟨Q, 1, by rw [mul_comm Q X, ← hq, one_mul, sub_add_cancel]⟩
    have hd : X^(S-D) ∣ F := hc.pow_left.dvd_of_dvd_mul_right ⟨P, he'⟩
    refine ⟨fun r hr => X_pow_dvd_iff.mp hd r (by omega), ?_⟩
    rw [ite_eq_left h]
    obtain ⟨Q, hq⟩ := hd
    rw [hq, mul_assoc] at he'
    have hqg := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) he'
    rw [← hqg, eval_mul, hg, mul_one, hq, mul_comm, ← coeff_zero_eq_eval_zero]
    simpa only [zero_add] using coeff_mul_X_pow Q (S-D) 0
  · have he' : P = X^(D-S) * (F * G) := by
      apply mul_left_cancel₀ (pow_ne_zero S (X_ne_zero (R := k)))
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, he]
    exact ⟨fun _ hr => by omega, by rw [ite_eq_right (not_le.mpr h), he', eval_mul,
      eval_pow, eval_X, zero_pow (Nat.sub_pos_of_lt h).ne', zero_mul]⟩

theorem eq_on_chart [Infinite k] {F G a g : k[X]} (ha : a.eval 0 = 1) (hg : g.eval 0 = 1)
    (he : ∀ b : k, b ≠ 0 → g.eval b ≠ 0 → a.eval b ≠ 0 → F.eval b = G.eval b) :
    F = G := by
  have ha0 : a ≠ 0 := fun h => by rw [h, eval_zero] at ha; exact zero_ne_one ha
  have hg0 : g ≠ 0 := fun h => by rw [h, eval_zero] at hg; exact zero_ne_one hg
  have ht := ((Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0)).sdiff
    ((finite_setOfPred_isRoot hg0).union (finite_setOfPred_isRoot ha0))
  apply eq_of_infinite_eval_eq
  exact ht.mono fun b hb => he b hb.1.2 (fun z => hb.2 (.inl z)) (fun z => hb.2 (.inr z))

end ABCHeight.InverseWitt
end

section
/-! # Clearing the reciprocal denominator on the projective Witt arc -/

namespace ABCHeight.InverseWitt

open WittVector

variable {p : ℕ} [hp : Fact p.Prime] {k l : Type*} [CommRing k] [CommRing l]
  [CharP k p] [CharP l p]

theorem truncate_ppow (h : ℕ) :
    truncate (h+1) ((p : WittVector p k)^(h+1)) = 0 := by
  apply (mem_ker_truncate _ _).mpr
  exact fun _ hj => coeff_p_pow_eq_zero _ _ hj.ne

theorem truncate_pow_zero (h : ℕ) (E : WittVector p k) (hE : E.coeff 0 = 0) :
    truncate (h+1) (E^(h+1)) = 0 := by
  let T := drop E
  have he : E^(h+1) = verschiebung (T^(h+1) * (p : WittVector p k)^h) := by
    calc
      E^(h+1) = E * E^h := pow_succ' E h
      _ = verschiebung (T * WittVector.frobenius (E^h)) := by
        rw [verschiebung_mul_frobenius, show verschiebung T = E from V_drop E hE]
      _ = _ := by
        rw [map_pow, ← V_drop E hE, frobenius_verschiebung, mul_pow, ← mul_assoc]
        change verschiebung (T * T^h * (p : WittVector p k)^h) = _
        rw [← pow_succ']
  apply (mem_ker_truncate _ _).mpr
  rw [he]
  rintro (_|j) hj
  · exact verschiebung_coeff_zero _
  · rw [verschiebung_coeff_succ]
    exact mul_pow_charP_coeff_zero _ (Nat.lt_of_succ_lt_succ hj)

theorem F_map (f : k →+* l) (W : WittVector p k) :
    WittVector.map f (WittVector.frobenius W) =
      WittVector.frobenius (WittVector.map f W) := by
  ext j
  rw [map_coeff, coeff_frobenius_charP, coeff_frobenius_charP, map_coeff, map_pow]

/-- The residue of the denominator and its complementary Witt vector. -/
def arcA (t : k) (R : WittVector p k) : k := 1 + t * R.coeff 0

def arcD (t : k) (R : WittVector p k) : WittVector p k :=
  1 + (teichmuller p t - p) * R

def arcE (t : k) (R : WittVector p k) : WittVector p k :=
  teichmuller p (arcA t R) - arcD t R

/-- A geometric series clearing the denominator in length h+1.
The remainder fixes the special fiber even above that length. -/
def arcN (h : ℕ) (t : k) (R : WittVector p k) : WittVector p k :=
  (∑ j ∈ Finset.range (h+1), (arcE t R)^j * (teichmuller p (arcA t R))^(h-j)) +
    (arcE t R)^(h+1) * B (WittVector.frobenius R)

def arcDiff (h : ℕ) (t : k) (R : WittVector p k) : WittVector p k :=
  teichmuller p (t * arcA t R ^ h) - arcN h t R * (teichmuller p t - p)

def arcY (h : ℕ) (t : k) (R : WittVector p k) : WittVector p k :=
  drop (arcDiff h t R)

omit hp [CharP k p] in
theorem arcA_zero (R : WittVector p k) : arcA 0 R = 1 := by
  rw [arcA, zero_mul, add_zero]

theorem arcY_map (f : k →+* l) (h : ℕ) (t : k) (R : WittVector p k) :
    WittVector.map f (arcY h t R) = arcY h (f t) (WittVector.map f R) := by
  simp only [arcY, drop_map, arcDiff, arcN, arcE, arcD, arcA, map_coeff,
    map_add, map_sub, map_mul, map_one, map_natCast, map_pow, map_teichmuller, map_sum,
    B_map, F_map]

theorem arcE_coeff_zero (t : k) (R : WittVector p k) : (arcE t R).coeff 0 = 0 := by
  let c : WittVector p k →+* k := constantCoeff
  have hc : c p = 0 := coeff_p_zero p k
  change c (arcE t R) = 0
  rw [arcE, arcD, map_sub, map_add, map_one, map_mul, map_sub, hc, sub_zero]
  change arcA t R - (1 + t * R.coeff 0) = 0
  exact sub_self _

theorem arcN_coeff_zero (h : ℕ) (t : k) (R : WittVector p k) :
    (arcN h t R).coeff 0 = arcA t R ^ h := by
  let c : WittVector p k →+* k := constantCoeff
  have hE : c (arcE t R) = 0 := arcE_coeff_zero _ _
  change c (arcN h t R) = _
  rw [arcN, map_add, map_mul, map_pow, hE, zero_pow (Nat.succ_ne_zero _), zero_mul,
    add_zero, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, Nat.sub_zero, map_pow]
    rfl
  · intro j _ hj
    rw [map_mul, map_pow, hE, zero_pow hj, zero_mul]
  · intro nh
    exact (nh (Finset.mem_range.mpr (Nat.succ_pos h))).elim

theorem arcDiff_coeff_zero (h : ℕ) (t : k) (R : WittVector p k) :
    (arcDiff h t R).coeff 0 = 0 := by
  let c : WittVector p k →+* k := constantCoeff
  have hc : c p = 0 := coeff_p_zero p k
  change c (arcDiff h t R) = _
  rw [arcDiff, map_sub, map_mul c, map_sub, hc, sub_zero]
  change t * arcA t R ^ h - (arcN h t R).coeff 0 * t = 0
  rw [arcN_coeff_zero, mul_comm, sub_self]

theorem arcN_mul_arcD (h : ℕ) (t : k) (R : WittVector p k) :
    arcN h t R * arcD t R =
      teichmuller p (arcA t R) ^ (h+1) +
        arcE t R ^ (h+1) * (B (WittVector.frobenius R) * arcD t R - 1) := by
  have he := geom_sum₂_mul (arcE t R) (teichmuller p (arcA t R)) (h+1)
  have he' : arcE t R - teichmuller p (arcA t R) = -arcD t R := by
    rw [arcE, sub_right_comm, sub_self, zero_sub]
  rw [he', mul_neg] at he
  simp only [Nat.add_sub_cancel] at he
  unfold arcN
  linear_combination -he

theorem arcN_zero (h : ℕ) (R : WittVector p k) :
    arcN h 0 R = B (WittVector.frobenius R) := by
  have hd : arcD 0 R = 1 - verschiebung (WittVector.frobenius R) := by
    rw [arcD, teichmuller_zero, zero_sub, neg_mul, verschiebung_frobenius, mul_comm, sub_eq_add_neg]
  have he := arcN_mul_arcD h 0 R
  rw [hd, B_mul, sub_self, mul_zero, add_zero, arcA_zero, map_one, one_pow] at he
  exact B_unique _ _ he

theorem arcY_zero (h : ℕ) (R : WittVector p k) :
    arcY h 0 R = WittVector.frobenius (B (WittVector.frobenius R)) := by
  apply verschiebung_injective p k
  rw [arcY, V_drop _ (arcDiff_coeff_zero _ _ _), verschiebung_frobenius, arcDiff, zero_mul,
    teichmuller_zero, zero_sub, zero_sub, mul_neg, neg_neg, arcN_zero]

end ABCHeight.InverseWitt
end
