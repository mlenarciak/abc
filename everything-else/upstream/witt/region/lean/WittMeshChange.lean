import WittMeshCost

/-! # Evaluation in the universal coordinates -/

noncomputable section
namespace ABCHeight.WittArc.Mesh
open WittVector Finset
variable {p a b L : ℕ} [Fact p.Prime] {k : Type*} [Field k]

def point (p L : ℕ) (k : Type*) [Field k] : WittVector p (MP k) :=
  init L (WittVector.mk p MvPolynomial.X)

omit [Fact p.Prime] in
lemma point_small : Small L 1 (point p L k) := by
  intro j
  rw [point,coeff_init,coeff_mk,one_mul]
  split
  · exact Box.var p ‹j < L›
  · exact Box.zero _ _

lemma map_init {K F : Type*} [CommRing K] [CommRing F] (v : K →+* F)
    (b : ℕ) (Z : WittVector p K) :
    WittVector.map v (init b Z) = init b (WittVector.map v Z) := by
  ext1 j
  rw [map_coeff,coeff_init,coeff_init,map_coeff]
  split <;> simp

lemma read_point (T : WittVector p k) :
    WittVector.map (MvPolynomial.eval T.coeff) (point p L k) = init L T := by
  rw [point,map_init]
  congr 1
  ext1 j
  rw [map_coeff,coeff_mk,MvPolynomial.eval_X]

lemma truncate_init (Z : WittVector p k) (L : ℕ) :
    truncate L (init L Z) = truncate L Z := by
  apply TruncatedWittVector.ext
  intro i
  rw [coeff_truncate,coeff_truncate,coeff_init,ite_eq_left i.isLt]

lemma init_truncated {W Z : WittVector p k} (H : truncate L W = truncate L Z)
    (hb : b ≤ L) : init b W = init b Z := by
  ext1 j
  rw [coeff_init,coeff_init]
  split
  · exact congrArg (fun U : TruncatedWittVector p L k => U.coeff ⟨j,by omega⟩) H
  · rfl

lemma truncate_partial (a : ℕ) {W Z : WittVector p k} (H : truncate L W = truncate L Z) :
    truncate L (partialSum a W) = truncate L (partialSum a Z) := by
  simp only [partialSum,map_sum,map_mul,map_pow,map_neg,H]

lemma coeff_top {U V : WittVector p k} {h : ℕ} (H : truncate (h+1) U = truncate (h+1) V) :
    U.coeff h = V.coeff h :=
  congrArg (fun Z : TruncatedWittVector p (h+1) k => Z.coeff ⟨h,by omega⟩) H

lemma map_head {K F : Type*} [CommRing K] [CommRing F] (v : K →+* F)
    (b : ℕ) (Z : WittVector p K) :
    WittVector.map v (head b Z) = head b (WittVector.map v Z) := by
  rw [head,map_neg,map_init,map_neg,head]

lemma head_truncated {W Z : WittVector p k} (H : truncate L W = truncate L Z)
    (hb : b ≤ L) : head b W = head b Z := by
  rw [head,head,init_truncated (W := -W) (Z := -Z) (by rw [map_neg,map_neg,H] : truncate L (-W) = truncate L (-Z)) hb]

lemma read_left (a b : ℕ) (Z : WittVector p k) :
    MvPolynomial.eval Z.coeff ((left b (point p (a+b+1) k)).coeff (a+b)) =
      (left b Z).coeff (a+b) := by
  rw [← map_coeff,left,map_add,map_mul,map_mul,map_natCast,read_point,map_head,
    show WittVector.map (MvPolynomial.eval Z.coeff) (partialSum b (point p (a+b+1) k)) =
      partialSum b (init (a+b+1) Z) by
        simp only [partialSum,map_sum,map_mul,map_pow,map_neg,map_natCast,read_point]]
  apply coeff_top
  rw [left,map_add,map_mul,map_mul,truncate_init,
    head_truncated (truncate_partial b (truncate_init Z (a+b+1))) (by omega : b ≤ a+b+1),
    map_add,map_mul,map_mul]

lemma read_right_at (a b h : ℕ) (hb : b ≤ h+1) (Z : WittVector p k) :
    MvPolynomial.eval Z.coeff ((right a b (point p (h+1) k)).coeff (h)) =
      (right a b Z).coeff (h) := by
  rw [← map_coeff,right,map_sub,map_neg,map_mul,map_mul,map_natCast,map_sub,map_head,
    read_point,show WittVector.map (MvPolynomial.eval Z.coeff) (partialSum a (point p (h+1) k)) =
      partialSum a (init (h+1) Z) by
        simp only [partialSum,map_sum,map_mul,map_pow,map_neg,map_natCast,read_point]]
  apply coeff_top
  rw [right,map_sub,map_neg,map_mul,map_mul,map_sub,
    head_truncated (truncate_init Z (h+1)) hb,
    truncate_partial a (truncate_init Z (h+1)),truncate_init,map_sub,map_neg,map_mul,map_mul,map_sub]

lemma read_right (a b : ℕ) (Z : WittVector p k) :
    MvPolynomial.eval Z.coeff ((right a b (point p (a+b+1) k)).coeff (a+b)) =
      (right a b Z).coeff (a+b) := read_right_at a b _ (by omega) Z

end ABCHeight.WittArc.Mesh
