import ABCHeight.Descent.Slice

/-!
# Scalar orders on the diagonal z = B+t
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

def nodeMap (w : σ → ℕ) (c : F) :
    ZP σ F →+* Polynomial (MP (Slice σ) F) :=
  (MvPolynomial.optionEquivLeft F (Slice σ)).toRingHom.comp (diagonal w c)

lemma nodeMap_shift (w : σ → ℕ) (c : F) (P : ZP σ F) :
    nodeMap w c P = (nodeMap w 0 P).comp (X + C (MvPolynomial.C c)) := by
  suffices nodeMap w c =
      (compRingHom (X+C (MvPolynomial.C c))).comp (nodeMap w (0:F)) by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [nodeMap,diagonal,specialize]
  cases i with
  | none => simp [nodeMap,diagonal,specialize,point,base]
  | some i =>
    simp [nodeMap,diagonal,specialize,point,base,slot,amp,delta,
      MvPolynomial.optionEquivLeft_X_none]

def line (w : σ → ℕ) (P : ZP σ F) (d : Slice σ →₀ ℕ) : F[X] :=
  scalar d (nodeMap w 0 P)

theorem order_member (w : σ → ℕ) (c : F) {P : ZP σ F} {d : Slice σ →₀ ℕ}
    (hn : line w P d ≠ 0) :
    d.optionElim (rootMultiplicity c (line w P d)) ∈ (diagonal w c P).support := by
  rw [← MvPolynomial.mem_support_coeff_optionEquivLeft F, MvPolynomial.mem_support_iff]
  change ((nodeMap w c P).coeff _).coeff _ ≠ 0
  rw [← scalar_coeff,nodeMap_shift]
  have hs : X + C (MvPolynomial.C c) = (X+C c : F[X]).map (MvPolynomial.C : F →+* MP (Slice σ) F) :=
    by rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  rw [hs,scalar_comp]
  exact first_shift_coeff hn c

end ABCHeight.Descent.Tangent
