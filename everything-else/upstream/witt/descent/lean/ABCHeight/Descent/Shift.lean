import ABCHeight.Descent.FlatCap
import ABCHeight.Descent.ScalarFactors

/-!
# Translating ordinary variables commutes with coefficient extraction

This works at every fixed amplitude index. No comparison of leading
degrees before and after the translation is needed.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

def shift (w : σ → ℕ) (c : F) : MP σ F[X] →+* MP σ F[X] :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i =>
    MvPolynomial.X i + MvPolynomial.C (C c * X ^ w i)

def shiftAux (w : σ → ℕ) (c : F) : ZP σ F[X] →+* ZP σ F[X] :=
  specialize MvPolynomial.C (MvPolynomial.X none) fun i =>
    MvPolynomial.X (some i) + MvPolynomial.C (C c * X ^ w i)

lemma pack_translate (w : σ → ℕ) (c : F) (P : ZP σ F) :
    pack (translate w c P) = shift w c (pack P) := by
  suffices pack.comp (translate w c) = (shift w c).comp pack by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [pack,translate,shift,specialize]
  cases i <;> simp [pack,translate,shift,specialize,point]

lemma translate_zero (w : σ → ℕ) (P : ZP σ F) :
    translate w 0 P = P := by
  suffices translate w 0 = RingHom.id (ZP σ F) by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [translate,specialize]
  cases i <;> simp [translate,specialize,point]

lemma amplitude_shift (w : σ → ℕ) (c : F) (P : MP σ F[X]) :
    amplitude w (shift w c P) = (amplitude w P).map (shiftAux w c) := by
  suffices (amplitude w).comp (shift w c) =
      (mapRingHom (shiftAux w c)).comp (amplitude w) by
    exact DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro a; simp [amplitude,shift,shiftAux,specialize]
  intro i
  simp [amplitude,shift,shiftAux,specialize,point]
  ring

lemma family_shift (w : σ → ℕ) (c : F) (H : ZP σ F[X]) :
    family (shiftAux w c H) = (family H).map (shift w c) := by
  suffices family.comp (shiftAux w c) =
      (mapRingHom (shift w c)).comp family by
    exact DFunLike.congr_fun this H
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [family,shift,shiftAux,specialize]
  cases i <;> simp [family,shift,shiftAux,specialize,point]

lemma layer_shift (w : σ → ℕ) (c : F) (μ b : ℕ) (P : ZP σ F) :
    (family (layer w μ (translate w c P))).coeff b =
      shift w c ((family (layer w μ P)).coeff b) := by
  rw [layer,pack_translate,amplitude_shift,coeff_map,family_shift,coeff_map,layer]

lemma negative_coeff (A : F[X]) (n l : ℕ) :
    ((-X)^n*A).coeff (l+n) = (-1)^n * A.coeff l := by
  rw [neg_pow,mul_assoc,← show C (-1:F) = -1 by simp,← map_pow,coeff_C_mul,coeff_X_pow_mul]

lemma shifted_least {w : σ → ℕ} {P : ZP σ F} {μ b n : ℕ}
    {Q : Polynomial (MP σ F[X])}
    (h : family (layer w μ P) = X^b*(X-C (MvPolynomial.C X))^n*Q)
    (c : F) (d : σ →₀ ℕ) (l : ℕ) :
    (((family (layer w μ (translate w c P))).coeff b).coeff d).coeff (l+n) =
      (-1)^n * (translate w c (unpack (Q.coeff 0))).coeff (d.optionElim l) := by
  rw [layer_shift,h,base_coeff,map_mul,map_pow,map_neg,← pack_coeff,pack_translate,pack_unpack]
  have hc : shift w c (MvPolynomial.C X) = MvPolynomial.C X := by simp [shift]
  rw [hc,← map_neg,← map_pow,MvPolynomial.coeff_C_mul,negative_coeff]

end ABCHeight.Descent.Tangent
