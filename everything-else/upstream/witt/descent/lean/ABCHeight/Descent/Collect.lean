import ABCHeight.Descent.Slice

/-!
# Interchanging the distinguished and ordinary polynomial variables
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {K L σ : Type*} [CommRing K] [CommRing L]

def collect : MP σ K[X] →+* Polynomial (MP σ K) :=
  MvPolynomial.eval₂Hom (mapRingHom MvPolynomial.C) (fun i => C (MvPolynomial.X i))

def extrude : Polynomial (MP σ K) →+* MP σ K[X] :=
  eval₂RingHom (MvPolynomial.eval₂Hom (MvPolynomial.C.comp C) MvPolynomial.X)
    (MvPolynomial.C X)

lemma extrude_C (A : MP σ K) : extrude (C A) = MvPolynomial.map C A := by
  suffices extrude.comp C = (MvPolynomial.map C : MP σ K →+* MP σ K[X]) by
    exact DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext <;> simp [extrude]

lemma extrude_X : extrude (X : Polynomial (MP σ K)) = MvPolynomial.C X := by
  simp [extrude]

lemma extrude_scalar (P : K[X]) :
    extrude (P.map (MvPolynomial.C : K →+* MP σ K)) = MvPolynomial.C P := by
  suffices extrude.comp (mapRingHom (MvPolynomial.C : K →+* MP σ K)) = MvPolynomial.C by
    exact DFunLike.congr_fun this P
  apply Polynomial.ringHom_ext
  · intro a; simp [extrude_C]
  simp [extrude_X]

lemma extrude_collect (P : MP σ K[X]) : extrude (collect P) = P := by
  suffices extrude.comp collect = (RingHom.id (MP σ K[X])) by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [collect,extrude_scalar]
  simp [collect,extrude_C]

lemma extrude_coeff (Q : Polynomial (MP σ K)) (d : σ →₀ ℕ) :
    (extrude Q).coeff d = scalar d Q := by
  induction Q using Polynomial.induction_on' with
  | add A B ha hb => simp [scalar_add,ha,hb]
  | monomial n A =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,extrude_C,extrude_X,
      ← map_pow,mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,mul_comm]
    simpa only [Polynomial.map_pow,Polynomial.map_X] using (scalar_separated d A (X^n)).symm

lemma realize (f : MP σ K →+* L) (P : MP σ K[X]) :
    MvPolynomial.eval₂Hom (mapRingHom (f.comp MvPolynomial.C))
      (fun i => C (f (MvPolynomial.X i))) P = (collect P).map f := by
  suffices MvPolynomial.eval₂Hom (mapRingHom (f.comp MvPolynomial.C))
      (fun i => C (f (MvPolynomial.X i))) = (mapRingHom f).comp collect by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [collect]
  simp [collect]

end ABCHeight.Descent.Tangent
