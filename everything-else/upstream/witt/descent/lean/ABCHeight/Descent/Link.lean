import ABCHeight.Descent.Cost

/-!
# Relating the scalar order estimates to the original amplitude

B is moved to the coefficient ring before taking the amplitude.
After shifting z to B+t, every scalar line is bounded in degree by
the original amplitude degree and contains the corresponding peak
coefficient at exactly that index.
-/
noncomputable section
namespace ABCHeight.Descent.Tangent

open Polynomial

variable {F σ : Type*} [CommRing F]

def pack : ZP σ F →+* MP σ F[X] :=
  specialize (MvPolynomial.C.comp C) (MvPolynomial.C X) MvPolynomial.X

def unpack : MP σ F[X] →+* ZP σ F :=
  MvPolynomial.eval₂Hom (eval₂RingHom MvPolynomial.C (MvPolynomial.X none))
    (fun i => MvPolynomial.X (some i))

lemma unpack_pack (P : ZP σ F) : unpack (pack P) = P := by
  suffices (unpack.comp pack : ZP σ F →+* ZP σ F) = RingHom.id _ by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [pack,unpack,specialize]
  cases i <;> simp [pack,unpack,specialize,point]

def atNode : ZP σ F[X] →+* MP (Slice σ) F :=
  specialize (eval₂RingHom MvPolynomial.C (MvPolynomial.X (some none)))
    (MvPolynomial.X (some none) + MvPolynomial.X none)
    (fun i => MvPolynomial.X (some (some i)))

theorem nodeMap_eq (w : σ → ℕ) (P : ZP σ F) :
    nodeMap w 0 P = (amplitude w (pack P)).map atNode := by
  suffices nodeMap w 0 =
      ((mapRingHom atNode).comp ((amplitude w).comp pack) :
        ZP σ F →+* Polynomial (MP (Slice σ) F)) by
    exact DFunLike.congr_fun this P
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [nodeMap,diagonal,atNode,amplitude,pack,specialize]
  cases i with
  | none => simp [nodeMap,diagonal,atNode,amplitude,pack,specialize,point,base]
  | some i =>
    simp [nodeMap,diagonal,atNode,amplitude,pack,specialize,point,base,slot,amp,delta,
      MvPolynomial.optionEquivLeft_X_none]

def width (w : σ → ℕ) (P : ZP σ F) : ℕ := (amplitude w (pack P)).natDegree

theorem ray_width (w : σ → ℕ) (P : ZP σ F) (d : σ →₀ ℕ) (b j : ℕ) :
    (ray w P d b j).natDegree ≤ width w P := by
  apply (ray_degree w P d b j).trans
  rw [nodeMap_eq]
  exact natDegree_map_le

theorem ray_peak (w : σ → ℕ) (P : ZP σ F) (d : σ →₀ ℕ) (b j : ℕ) :
    (ray w P d b j).coeff (width w P) =
      (atNode (peak w (pack P))).coeff ((d.optionElim b).optionElim j) := by
  rw [ray,line,scalar_coeff,nodeMap_eq,coeff_map]
  rfl

theorem ray_nonzero (w : σ → ℕ) {P : ZP σ F} {d : σ →₀ ℕ} {b j : ℕ}
    (hn : (d.optionElim b).optionElim j ∈ (atNode (peak w (pack P))).support) :
    ray w P d b j ≠ 0 := by
  rw [MvPolynomial.mem_support_iff,← ray_peak] at hn
  exact fun h => hn (by rw [h,coeff_zero])

end ABCHeight.Descent.Tangent
