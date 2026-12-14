import WittStretchSpec

/-!
# Multiplication by a constant normalized unit

The homogeneous weight of a layer does not change under Z ↦ Z B(A).
On the W-chart this operation is affine. Its highest part is multiplication
by the Frobenius of 1−V(A), without any change in the index.
-/

noncomputable section
namespace ABCHeight.WittArc

open Finset WittVector MvPolynomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

def multiplier (A : WittVector p k) : WittVector p k :=
  WittVector.frobenius (1 - verschiebung A)

lemma B_affine (W A : WittVector p k) :
    B W * B A = B (W * multiplier A + A) := by
  apply B_unique
  have he : 1 - verschiebung (W * multiplier A + A) =
      (1-verschiebung W)*(1-verschiebung A) := by
    rw [map_add,multiplier,verschiebung_mul_frobenius]
    ring
  rw [he,mul_mul_mul_comm,B_mul,B_mul,mul_one]

def stretchRaw (Q : MP k) (A : WittVector p k) : MP k :=
  eval₂Hom C ((WittVector.mk p X : WittVector p (MP k)) * WittVector.map C (B A)).coeff Q

lemma stretchRaw_eval (Q : MP k) (Z A : WittVector p k) :
    eval Z.coeff (stretchRaw Q A) = eval (Z * B A).coeff Q := by
  have hc : (eval Z.coeff).comp C = RingHom.id k := RingHom.ext fun t => eval_C t
  have hw : WittVector.map (eval Z.coeff) (WittVector.map C (B A)) = B A := by
    ext1 j
    exact eval_C _
  have hx : WittVector.map (eval Z.coeff) (WittVector.mk p X : WittVector p (MP k)) = Z := by
    ext1 j
    exact eval_X (f := Z.coeff) j
  rw [stretchRaw,map_eval₂Hom,hc]
  simp_rw [← WittVector.map_coeff,map_mul,hx,hw]
  rfl

omit [CharP k p] in
lemma times_same (Z Z' V : WittVector p k) {h : ℕ}
    (hZ : ∀ i < h, Z.coeff i = Z'.coeff i) :
    ∀ i < h, (Z*V).coeff i = (Z'*V).coeff i := by
  have he : truncate h Z = truncate h Z' := by
    apply TruncatedWittVector.ext
    intro i
    exact hZ i i.isLt
  have hm : truncate h (Z*V) = truncate h (Z'*V) := by rw [map_mul,map_mul,he]
  intro i hi
  exact congrArg (fun U : TruncatedWittVector p h k => U.coeff ⟨i,hi⟩) hm

def stretch (h : ℕ) (Q : MP k) (A : WittVector p k) : MP k :=
  trim (h+1) (stretchRaw Q A)

lemma stretch_eval {h : ℕ} {Q : MP k} (hQ : ∀ e ∈ Q.support, Fits (h+1) e)
    (Z A : WittVector p k) :
    eval Z.coeff (stretch h Q A) = eval (Z * B A).coeff Q := by
  let Z' := WittVector.mk p fun j => if j < h+1 then Z.coeff j else 0
  have he : ∀ j < h+1, Z'.coeff j = Z.coeff j := by
    intro j hj
    exact ite_eq_left hj
  rw [stretch,eval_trim]
  exact (stretchRaw_eval Q Z' A).trans (eval_same hQ (times_same _ _ _ he))

end ABCHeight.WittArc
