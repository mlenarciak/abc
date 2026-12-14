import ABCHeight.Descent.Link
import ABCHeight.Descent.Fixed

/-!
# The same polynomial read in three variable orders

The ordinary variables can be indexed by any type. B is the
distinguished inner variable, z the outer one.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

lemma family_eq {K τ : Type*} [CommRing K] :
    (family : ZP τ K →+* Polynomial (MP τ K)) = (MvPolynomial.optionEquivLeft K τ).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [family,specialize]
  cases i <;> simp [family,specialize,point,MvPolynomial.optionEquivLeft_X_none]

lemma collect_pack (P : ZP σ F) : collect (pack P) = family P := by
  suffices (collect.comp pack : ZP σ F →+* Polynomial (MP σ F)) = family by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [collect,pack,family,specialize]
  cases i <;> simp [collect,pack,family,specialize,point]

lemma pack_unpack (P : MP σ F[X]) : pack (unpack P) = P := by
  suffices (pack.comp unpack : MP σ F[X] →+* MP σ F[X]) = RingHom.id _ by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · suffices pack.comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X none)) =
        (MvPolynomial.C : F[X] →+* MP σ F[X]) by
      simpa only [RingHom.comp_apply,unpack,MvPolynomial.eval₂Hom_C,RingHom.id_apply] using
        DFunLike.congr_fun this a
    apply Polynomial.ringHom_ext
    · intro a; simp [pack,specialize]
    simp [pack,specialize,point]
  simp [pack,unpack,specialize,point]

lemma family_coeff (P : ZP σ F) (d : σ →₀ ℕ) (b : ℕ) :
    ((family P).coeff b).coeff d = P.coeff (d.optionElim b) := by
  have he := MvPolynomial.optionEquivLeft_coeff_some_coeff_none F σ (d.optionElim b) P
  rw [family_eq]
  simpa using he

lemma pack_coeff (P : ZP σ F) (d : σ →₀ ℕ) (b : ℕ) :
    ((pack P).coeff d).coeff b = P.coeff (d.optionElim b) := by
  calc
    _ = ((extrude (collect (pack P))).coeff d).coeff b := by rw [extrude_collect]
    _ = _ := by rw [extrude_coeff,scalar_coeff,collect_pack,family_coeff]

lemma unpack_coeff (A : MP σ F[X]) (d : σ →₀ ℕ) (b : ℕ) :
    (unpack A).coeff (d.optionElim b) = (A.coeff d).coeff b := by
  rw [← pack_coeff,pack_unpack]

def flat : ZP σ F[X] →+* MP (Slice σ) F :=
  specialize (eval₂RingHom MvPolynomial.C (MvPolynomial.X (some none)))
    (MvPolynomial.X none) (fun i => MvPolynomial.X (some (some i)))

lemma family_flat (H : ZP σ F[X]) :
    family (flat H) = (family H).map unpack := by
  suffices (family.comp flat : ZP σ F[X] →+* Polynomial (ZP σ F)) =
      (mapRingHom unpack).comp family by
    exact DFunLike.congr_fun this H
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · suffices (family.comp flat).comp MvPolynomial.C =
        ((mapRingHom unpack).comp family).comp (MvPolynomial.C : F[X] →+* ZP σ F[X]) by
      exact DFunLike.congr_fun this a
    apply Polynomial.ringHom_ext
    · intro a; simp [flat,unpack,family,specialize]
    simp [flat,unpack,family,specialize,point]
  cases i <;> simp [flat,unpack,family,specialize,point]

lemma flat_coeff (H : ZP σ F[X]) (d : σ →₀ ℕ) (b j : ℕ) :
    (flat H).coeff ((d.optionElim b).optionElim j) =
      (((family H).coeff j).coeff d).coeff b := by
  rw [← family_coeff,family_flat,coeff_map,unpack_coeff]

lemma family_node (H : ZP σ F[X]) :
    family (atNode H) = ((family H).comp (X+C (MvPolynomial.C X))).map unpack := by
  suffices (family.comp atNode : ZP σ F[X] →+* Polynomial (ZP σ F)) =
      (mapRingHom unpack).comp ((compRingHom (X+C (MvPolynomial.C X))).comp family) by
    exact DFunLike.congr_fun this H
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · suffices (family.comp atNode).comp MvPolynomial.C =
        ((mapRingHom unpack).comp ((compRingHom (X+C (MvPolynomial.C X))).comp family)).comp
        (MvPolynomial.C : F[X] →+* ZP σ F[X]) by
      exact DFunLike.congr_fun this a
    apply Polynomial.ringHom_ext
    · intro a; simp [atNode,unpack,family,specialize]
    simp [atNode,unpack,family,specialize,point]
  cases i <;> simp [atNode,unpack,family,specialize,point,add_comm]

end ABCHeight.Descent.Tangent
